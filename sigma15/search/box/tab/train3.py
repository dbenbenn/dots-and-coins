"""train3.py T.pt START.pt SECONDS TAG : the training of box/train2.py (same table, sampler, hard set, results) with value and gradient of the kernels from kstep.cpp. Env as train2.py; REF (100) steps between two renewals of the hard set."""
import sys,os,ctypes; import numpy as np; exec(open('box/train2.py').read().split("if __name__=='__main__'")[0]); LB=ctypes.CDLL('box/tab/kstep.so'); FL=float(os.environ['FLOOR']) if 'FLOOR' in os.environ else None          # FLOOR: only what lies above it counts (weights Phi - FLOOR), so nothing pushes the level down further
os.environ.setdefault('OMP_WAIT_POLICY','PASSIVE'); W=B+1; S_=40; F=torch.float32; P=lambda t:ctypes.c_void_p(t.data_ptr()); cf=ctypes.c_float; cl=ctypes.c_long; REF=int(os.environ.get('REF','100'))
def prep(R):
    i,a=hat(R); cs=torch.zeros(len(R),3,S_)
    for x,y,u in corners(R): k=3-x-y; cs[:,k,:NM]=torch.cos(torch.acos(u)[:,None]*modes).float()
    return i.int().contiguous(),a.contiguous(),cs
def parts(M):
    D=M.sum(0); Mp=torch.zeros(W,W,S_); Mp[:,:,:NM]=M.permute(1,2,0); z=torch.zeros(1); return Mp,D.diagonal()[1:].contiguous(),torch.cat([D.diagonal(1)[1:],z]).contiguous(),(2*M[0,0,1:]).contiguous(),float(3*M[0,0,0]/((n-1)*(n-2)/2))
def kval(p,q): i,a,cs=p; Mp,D0,D1,ln,c0=q; v=torch.full((len(i),),c0); LB.kval(cl(len(i)),W,P(Mp),P(D0),P(D1),P(ln),cf(2/(n-2)),P(i),P(a),P(cs),P(v)); return v
_ker=ker
def ker(R,M=None): return kval(prep(R),parts(M)) if M is not None else _ker(R)          # used by climb
def grad(p,w,Q):          # gradient of sum w v with respect to Q = L mask
    i,a,cs=p; g=torch.zeros(W,W,S_); g1=torch.zeros(3*W); LB.kgrad(cl(len(i)),W,P(w),cf(2/(n-2)),P(i),P(a),P(cs),P(g),P(g1)); G=g[:,:,:NM].permute(2,0,1).contiguous(); k=torch.arange(B)+1; G[:,k,k]+=g1[:B]; G[:,k[:-1],k[1:]]+=g1[W:W+B-1]; G[0,0,1:]+=2*g1[2*W:2*W+B]; G[0,0,0]+=3*w.sum()/((n-1)*(n-2)/2); return (G+G.transpose(1,2))@Q
DT=float(os.environ.get('THIN','0'))          # THIN=x: triangles whose smallest side is below .11 must be lower by x (Lean's bound for thin pieces is coarser)
if DT: _lin=lin; lin=lambda R:_lin(R)+DT*(R.min(1).values<.11).float()
TINY=float(os.environ.get('TINY','0'))          # TINY=x: triangles with largest side below .003 lower by x more (the smallest cell of Lean's check)
if TINY: _lin2=lin; lin=lambda R:_lin2(R)+TINY*(R.max(1).values<.003).float()
FARX=float(os.environ.get('FARX','0'))          # FARX=x: triangles with largest side above 10 that are narrow (smallest side < .02 of it) or nearly degenerate must be lower by x (Lean's angle range covers two steps there)
if FARX: _lin3=lin; lin=lambda R:_lin3(R)+FARX*((R.max(1).values>10)&((R.min(1).values<.02*R.max(1).values)|(R.sum(1)-2*R.max(1).values<.01))).float()
PULL=float(os.environ.get('PULL','0')); L00=L.detach().clone()          # PULL=x: after every step L goes back by the share x (shrinking with the step size) toward the certificate the run started from (keeps weights that the sampled triangles hardly see from drifting)
DRAW=int(os.environ.get('DRAW','0'))          # DRAW=n: at every renewal n triangles more, drawn as in mine.py (each T cell counts the same, sides on nodes, third side at an angle step)
if DRAW:
    _ns=torch.tensor(np.asarray(NS,float)); _K=len(_ns)-1; _W=_ns[1:]-_ns[:-1]
    def _side(n): k=torch.randint(0,_K,(n,)); x=_ns[k]+_W[k]*torch.rand(n).double(); e=torch.rand(n)<.4; return torch.where(e,_ns[k]+(2*torch.randint(0,2,(n,))-1)*1e-7*(1+_ns[k]),x).clamp(1e-3,56)
    def draw(n):
        x,y,z=_side(n),_side(n),_side(n); t=torch.randint(1,1024,(n,))*np.pi/1024; z=torch.where(torch.rand(n)<.34,(x*x+y*y-2*x*y*torch.cos(t)).clamp(min=0).sqrt(),z); k=(torch.searchsorted(_ns,x)-1+torch.randint(0,40,(n,))-20).clamp(0,_K-1)
        y=torch.where(torch.rand(n)<.25,_ns[k]+_W[k]*torch.rand(n).double(),y); R=torch.stack([x,y,z],1); q=R.sort(1).values; return R[(q[:,0]>1e-3)&(q[:,2]<56)&(q[:,0]+q[:,1]>q[:,2]*(1+1e-6))]
if __name__=='__main__':
    if 'CHECK' in os.environ:
        C=sample(20000); Q=(L*mask[:,:,None]).detach(); M=Q@Q.transpose(1,2); v0=_ker(C,M); v1=ker(C,M); print('value: largest difference %.2e of %.1f'%((v0-v1).abs().max(),v0.abs().max())); w=torch.softmax(v0/2,0); w[w<1e-7]=0; (_ker(C)*w).sum().backward(); G=grad(prep(C),w,Q)*mask[:,:,None]; print('gradient: largest difference %.2e of %.2e'%((G-L.grad).abs().max(),G.abs().max())); sys.exit()
    H=[np.load(f)['C'] for f in os.environ.get('HARD','').split(',') if f]; C=torch.cat([sample(60000)]+[torch.tensor(h).double().clamp(1e-6,56) for h in H]); C=C[ok(C)]; opt=torch.optim.Adam([L],betas=(.9,.99),eps=float(os.environ.get('EPS','1e-8'))); t0=time.time(); it=0; T0=float(os.environ.get('T0','.05')); T1=float(os.environ.get('T1','.02')); lr0=float(os.environ.get('LR','.0015')); worst=[]; print('nodes',B,'constant %.3f'%C1,'triangles at the start',len(C),flush=True); tp=0
    with torch.no_grad():
        while (fr:=(time.time()-t0)/secs)<1:
            T=T0*(T1/T0)**fr; opt.param_groups[0]['lr']=lr0*(.03)**fr; Q=L*mask[:,:,None]; M=Q@Q.transpose(1,2); q=parts(M)
            if it%REF==0:
                f=lambda X:kval(prep(X),q)+lin(X); A=torch.cat([sample(60000),draw(DRAW).to(C)]) if DRAW else sample(60000); a=f(A); A=A[a.argsort(descending=True)[:3000]]; A,a=climb(A,8,M); w=a.max().item(); v=f(C); j=v.argsort(descending=True); Y,y=climb(C[j[:3000]],3,M); C=torch.cat([C,A,Y]); v=torch.cat([v,a,y]); j=v.argsort(descending=True); r=j[NP*2//3:]; j=torch.cat([j[:NP*2//3],r[torch.randperm(len(r))[:NP//3]]]); mx=v[j[0]].item(); C=C[j]; g=lin(C); p=prep(C); worst.append(mx); lev=v[j[min(1000,len(j)-1)]].item()
                if time.time()-tp>30: tp=time.time(); print('%5.0fs it %d T %.3f max Phi %.3f (fresh %.3f, mean of last 20: %.3f, 1000th %.3f) worst %s'%(time.time()-t0,it,T,mx,w,np.mean(worst[-20:]),lev,C[0].numpy().round(4)),flush=True); torch.save({'L':Q.clone(),'nodes':nodes,'q':c['q'],'mx':mx},tag+'.pt'); np.savez(tag+'.hard.npz',C=C.numpy())
            v=kval(p,q)+g; w=torch.softmax(v/T,0) if FL is None else (v-FL).clamp(min=0); w=w/w.sum().clamp(min=.2*float(FL is not None)+1e-30) if FL is not None else w; w[w<1e-7]=0; L.grad=grad(p,w,Q)*mask[:,:,None]; opt.step(); it+=1
            if PULL: L.lerp_(L00,PULL*.03**fr)
    torch.save({'L':(L*mask[:,:,None]).detach(),'nodes':nodes,'q':c['q'],'mx':mx},tag+'.pt'); np.savez(tag+'.hard.npz',C=C.numpy()); print('end: %d iterations'%it)
