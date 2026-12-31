"""tp3.py N QFILE SECONDS [START.pt]: three-point certificate for the inequality of lp.py with the quadratics in QFILE (run_*.npz).
-G(X) + sum_k Q_k(X) = sum over triangles of Phi; Phi < 0 on all triangles proves G > 0. The rotation averages are sums over S samples."""
import lp; from lp import *; import torch
n=int(sys.argv[1]); z=np.load(sys.argv[2]); secs=float(sys.argv[3]); torch.set_num_threads(int(os.environ.get('TH',8))); torch.set_default_dtype(torch.float64); tag=os.environ.get('TAG','tp3_%d'%n)
q=z['q'].reshape(-1,6).copy(); S=int(os.environ.get('S','16384')); tri=n*(n-1)*(n-2)/6; NM=33
def base(C,S=None):
    """-G's share of each triangle, C = (m,3) sides"""
    C=C.numpy(); a,b,c=C.T; x=(a*a+b*b-c*c)/(2*a); y=np.sqrt(np.maximum(0,b*b-x*x)); X=np.zeros((len(C),3,2)); X[:,1,0]=a; X[:,2,0]=x; X[:,2,1]=y; F=feat(X).reshape(len(C),-1,6)
    M,N=F[...,1],F[...,2]; W=F[0,:,0]/3
    return torch.tensor(-((const(n)+n*(q[:,0]*W).sum())/tri+(M@(q[:,1]+q[:,3])+N@(q[:,2]+q[:,4]+q[:,5]))/(n-2)+(F[...,3]-M)@q[:,3]+(F[...,4]-N)@q[:,4]+(F[...,5]-N)@q[:,5]))
nodes=torch.tensor([0,.03,.06,.1,.14,.18,.22,.26,.3,.35,.42,.5,.65,.8,1,1.2,1.4,1.55,1.7,1.8,1.88,1.94,1.97,1.985,1.995,2.,2.005,2.012,2.02,2.03,2.045,2.07,2.12,2.25,2.45,2.7,3,3.25,3.46,3.65,3.85,4,4.15,4.5,5,5.5,6,7,8.,10.]); B=len(nodes)
L=torch.zeros(NM,B+1,B+1)+torch.eye(B+1)*.3+.01*torch.randn(NM,B+1,B+1); 
if len(sys.argv)>4: L=torch.load(sys.argv[4],weights_only=False)['L']
L.requires_grad_(); mask=torch.ones(NM,B+1); mask[1:,0]=0; mask[1:,B]=0; modes=torch.arange(NM)
def hat(r): r=r.clamp(max=9.9999); i=(torch.searchsorted(nodes,r.contiguous(),right=True)-1).clamp(0,B-2); return i,(r-nodes[i])/(nodes[i+1]-nodes[i])
def ker(R):
    Lm=L*mask[:,:,None]; M=Lm@Lm.transpose(1,2); i,a=hat(R); D=M.sum(0); ln=2*M[0,0,1:]
    d=(1-a)**2*D[i+1,i+1]+2*a*(1-a)*D[i+1,i+2]+a*a*D[i+2,i+2]+(1-a)*ln[i]+a*ln[i+1]; out=2*d.sum(1)/(n-2)+3*M[0,0,0]/((n-1)*(n-2)/2)
    for k in range(3):
        x,y=(k+1)%3,(k+2)%3; c=((R[:,x]**2+R[:,y]**2-R[:,k]**2)/(2*R[:,x]*R[:,y]).clamp(min=1e-9)).clamp(-1,1); cs=torch.cos(torch.acos(c)[:,None]*modes); ix,ax,iy,ay=i[:,x]+1,a[:,x],i[:,y]+1,a[:,y]
        T=lambda p,r:(M[:,p,r].T*cs).sum(1); out=out+2*((1-ax)*(1-ay)*T(ix,iy)+ax*(1-ay)*T(ix+1,iy)+(1-ax)*ay*T(ix,iy+1)+ax*ay*T(ix+1,iy+1))
    return out
def sample(N):
    def side(N): u=torch.rand(N); r=torch.rand(N); return torch.where(u<.2,2+.05*(r-.5),torch.where(u<.3,2+1e-6+.002*r,torch.where(u<.5,.5*r,torch.where(u<.8,4.5*r,torch.where(u<.93,14*r,nodes[(r*B).long()]))))).clamp(min=2e-3)
    a,b=side(N),side(N); u=torch.rand(N); lo=(a-b).abs(); hi=a+b; c=torch.where(u<.6,side(N),lo+(hi-lo)*torch.sin(torch.rand(N)*np.pi/2)**2); c=torch.maximum(torch.minimum(c,hi),lo).clamp(min=2e-3); t=torch.rand(N); b=torch.where(t<.15,a,b); c=torch.where(t<.05,a,c); C=torch.stack([a,b,torch.maximum(torch.minimum(c,a+b),(a-b).abs()).clamp(min=2e-3)],1); return C[ok(C)]
def ok(C): s=C.sort(1).values; return (s[:,2]<=s[:,0]+s[:,1]+1e-12)&(s[:,0]>1e-3)
def climb(C,g,k):
    v=ker(C)+g
    for _ in range(k):
        h=10**(-1-3*torch.rand(len(C),1)); D=(C+h*torch.randn_like(C)*(torch.rand_like(C)<.6)).clamp(min=1.1e-3); D=torch.where(ok(D)[:,None],D,C); gd=base(D); w=ker(D)+gd; m=w>v; C=torch.where(m[:,None],D,C); g=torch.where(m,gd,g); v=torch.maximum(v,w)
    return C,g
if __name__=='__main__':
    setup(S)
    X=starts(4,n,np.random.default_rng(0)); G=const(n)+feat(X)@q.ravel(); I=np.array([(i,j,k) for i in range(n) for j in range(i) for k in range(j)]); D=lambda x,i,j:np.linalg.norm(x[I[:,i]]-x[I[:,j]],axis=1)
    print('check -G = sum of triangle shares',(-G).round(1),[round(float(base(torch.tensor(np.stack([D(x,0,1),D(x,0,2),D(x,1,2)],1))).sum()),1) for x in X],flush=True)
    opt=torch.optim.Adam([L]); C=sample(40000); g=base(C); t0=time.time(); it=0; T0=1.5 if len(sys.argv)<5 else .3; best=1e9
    while time.time()-t0<secs:
        fr=(time.time()-t0)/secs; T=T0*(.05/T0)**fr
        for p in opt.param_groups: p['lr']=(.02 if len(sys.argv)<5 else .006)*(.03)**fr
        if it%20==0:
            with torch.no_grad():
                A=sample(30000); a=base(A); j=(ker(A)+a).argsort(descending=True)[:2500]; A,a=climb(A[j],a[j],4); j=(ker(C)+g).argsort(descending=True)[:2500]; Y,y=climb(C[j],g[j],3)
                C=torch.cat([C,A,Y]); g=torch.cat([g,a,y]); v=ker(C)+g; j=v.argsort(descending=True); r=j[16000:]; j=torch.cat([j[:16000],r[torch.randperm(len(r))[:9000]]]); mx=v[j[0]].item(); C,g=C[j],g[j]
            if it%200==0: print('%5.0fs it %d T %.3f max Phi %.3f bound on -G %.0f worst %s'%(time.time()-t0,it,T,mx,mx*tri,C[0].numpy().round(4)),flush=True); torch.save({'L':L.detach(),'q':q,'mx':mx},tag+'.pt')
        v=ker(C)+g; l=T*torch.logsumexp(v/T,0); opt.zero_grad(); l.backward(); opt.step(); it+=1
    setup(131072,(.37,.61))
    with torch.no_grad():
        A=torch.cat([sample(40000)]); v=ker(A)+base(A); j=(ker(C)+g).argsort(descending=True)[:20000]; w=ker(C[j])+base(C[j]); print('final, fresh samples of the rotations: random triangles %.0f, worst training triangles %.0f (bound on -G)'%(v.max()*tri,w.max()*tri))
