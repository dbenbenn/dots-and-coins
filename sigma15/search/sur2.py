"""sur2.py build FILE | train FILE SECONDS START.pt : triangle certificate for n = 15 with a fixed smooth bound T of the pair term.
build: T = interpolation in both distances (double node at 2, where the term jumps), MT cosine modes, plus a raise per pair of distance cells = largest error found there.
train: the certificate L alone against Phi_T (T is certified separately)."""
import sys; mode,fn=sys.argv[1:3]; secs_=sys.argv[3] if mode=='train' else '0'; st=sys.argv[4] if mode=='train' else 'tp3_15r.pt'
MT=int(__import__('os').environ.get('MT','128')); sys.argv=['tp3.py','15','q15.npz',secs_,st]; exec(open('tp3.py').read().split("if __name__")[0])
C2=ctypes.CDLL(H+'/cnt.so'); setup.__globals__['lib']=C2; setup(S); setup.__globals__['lib']=ctypes.CDLL(H+'/q.so'); setup(S); qf=q.copy(); qf[[i for i,v in enumerate(lp.LV) if v[0]!='hi']]=0
def pv(R): R=np.ascontiguousarray(R,float); o=np.zeros(len(R)); C2.pairval(len(R),P(R),P(np.ascontiguousarray(qf,np.float32)),P(o)); return -o      # -v, the term that T bounds
E2=1e-7; LL=sorted({round((i*i+i*j+j*j)**.5*2,9) for i in range(7) for j in range(7)}); SP=sorted({round(abs(l+e),7) for l in LL for e in (-2,2) if .3<abs(l+e)<10.2})   # kinks: a copy of the partner starts to touch the unit circle
NS=np.r_[.001,.002,.004,.007,.012,.02,.03,.045,.06,.08,np.arange(.1,.5,.03),np.arange(.5,4.2,.045),np.arange(4.2,6.2,.06),np.arange(6.2,10.1,.1),np.arange(10.3,14,.3),np.arange(14,20,.6),20,23,26,30,35,40,46,56]
NS=NS[np.abs(NS[:,None]-np.array(SP)).min(1)>.012]; NS=np.unique(np.round(np.r_[NS]+0,6)); NS=np.sort(np.r_[NS,[c+e for c in SP for e in (-.02,-.006,-.0015,-E2,E2,.0015,.006,.02)]]); NS=NS[np.r_[True,np.diff(NS)>1e-8]]; print('kinks',SP); BS=len(NS); NT=torch.tensor(NS)
def hatS(r): r=r.clamp(min=float(NS[0]),max=float(NS[-1])-1e-6); i=(torch.searchsorted(NT,r.contiguous(),right=True)-1).clamp(0,BS-2); return i,(r-NT[i])/(NT[i+1]-NT[i])
mt=torch.arange(MT); ZB=32   # bins of the angle for the raise
def Tv(R,Q,Z):
    i,a=hatS(R[:,0]); j,b=hatS(R[:,1]); cs=torch.cos(R[:,2:3]*mt); t=lambda p,r:(Q[p,r]*cs).sum(1); return (1-a)*(1-b)*t(i,j)+a*(1-b)*t(i+1,j)+(1-a)*b*t(i,j+1)+a*b*t(i+1,j+1)+Z[i,j,(R[:,2]/np.pi*ZB).long().clamp(0,ZB-1)]
def corner(C):
    o=[]
    for k in range(3): x,y=(k+1)%3,(k+2)%3; c=((C[:,x]**2+C[:,y]**2-C[:,k]**2)/(2*C[:,x]*C[:,y]).clamp(min=1e-9)).clamp(-1,1); o.append(torch.stack([C[:,x],C[:,y],torch.acos(c)],1))
    return torch.cat(o)
if mode=='build':
    TH=512; th=(np.arange(TH)+.5)/TH*np.pi; I,J=np.tril_indices(BS); v0=np.concatenate([pv(np.stack([np.repeat(NS[a],TH),np.repeat(NS[b],TH),np.tile(th,len(a))],1)) for a,b in zip(np.array_split(I,60),np.array_split(J,60))]).reshape(len(I),TH)
    c=v0@np.cos(np.outer(th,np.arange(MT)))*2/TH; c[:,0]/=2; c*=(1-(np.arange(MT)/MT)**2); Q=torch.zeros(BS,BS,MT); Q[I,J]=torch.tensor(c); Q[J,I]=torch.tensor(c); Z=torch.zeros(BS,BS,ZB); rng=np.random.default_rng(0); I,J=np.tril_indices(BS-1); print('nodes',BS,'cells',len(I),flush=True)
    for rep in range(int(os.environ.get('REP','10'))):
        x,y=rng.random((2,len(I))); x=np.where(rng.random(len(I))<.3,np.round(x),x); y=np.where(rng.random(len(I))<.2,np.round(y),y); K=4*ZB; t=(np.arange(K)+rng.random((len(I),1)))/K*np.pi; t[:,0]=0; t[:,-1]=np.pi; sm=NS[J]<.1; w=10**rng.uniform(-4,-.5,(int(sm.sum()),K//4)); t[sm,::4]=np.where(rng.random(w.shape)<.6,np.pi/2+w*rng.choice([-1,1],w.shape),np.where(rng.random(w.shape)<.5,w,np.pi-w))
        r=NS[I]+x*(NS[I+1]-NS[I])*(1-1e-9); s=NS[J]+y*(NS[J+1]-NS[J])*(1-1e-9); R=np.stack([np.repeat(r,K),np.repeat(s,K),t.ravel()],1); e=torch.tensor(np.concatenate([pv(b)-Tv(torch.tensor(b),Q,Z*0).numpy() for b in np.array_split(R,200)])); kb=torch.tensor((t.ravel()/np.pi*ZB).astype(int).clip(0,ZB-1)); i=torch.tensor(np.repeat(I,K)); j=torch.tensor(np.repeat(J,K))
        old=Z.clone(); z=Z.view(-1); z.scatter_reduce_(0,(i*BS+j)*ZB+kb,e,'amax'); U=torch.maximum(Z,Z.transpose(0,1)); Z=U
        z=Z[I,J].numpy(); print('rep',rep,'largest change %.2f'%(Z-old).max().item(),'raise: '+', '.join('[%g,%g) %.2f/%.2f'%(a,b,np.median(z[m]),z[m].max()) for a,b in ((0,.05),(.05,.3),(.3,1),(1,1.9),(1.9,2.1),(2.1,4),(4,10),(10,60)) for m in ((NS[J]>=a)&(NS[J]<b),)),flush=True)
    torch.save({'Q':Q,'Z':Z,'NS':NS,'q':q},fn); sys.exit()
d=torch.load(fn,weights_only=False); Q,Z=d['Q'],d['Z']; assert abs(d['NS']-NS).max()<1e-12
def lin(C): R=corner(C); return base(C)-torch.tensor(pv(R.numpy())).reshape(3,-1).sum(0)+torch.cat([Tv(b,Q,Z) for b in R.split(20000)]).reshape(3,-1).sum(0)
base_=base; exec(open('tp3.py').read().split("def climb")[1].join(['def climb','']).split("if __name__")[0].replace('base(','lin('))
sp=torch.tensor(np.r_[SP,LL[1:12],.02,.05])
def near(N):   # sides close to kinks and lattice distances
    c=sp[torch.randint(len(sp),(N,3))]+10**(-1-4*torch.rand(N,3))*torch.randn(N,3).sign(); f=sample(3*N)[:N]; m=torch.rand(len(f),3)<.75; c=torch.where(m,c[:len(f)],f).clamp(min=2e-3); return c[ok(c)]
opt=torch.optim.Adam([L]); C=torch.cat([sample(30000)]+[torch.tensor(np.load(f)['C'][:6000]) for f in sys.argv[5:5]+__import__('glob').glob('stress*.npz')]); g=lin(C); t0=time.time(); it=0; T0=float(os.environ.get('T0','.5')); tag=os.environ.get('TAG','sur2')
while time.time()-t0<secs:
    fr=(time.time()-t0)/secs; T=T0*(.05/T0)**fr
    for p in opt.param_groups: p['lr']=float(os.environ.get('LR','.006'))*(.03)**fr
    if it%20==0:
        with torch.no_grad():
            A=torch.cat([sample(15000),near(25000)]); a=lin(A); j=(ker(A)+a).argsort(descending=True)[:2500]; A,a=climb(A[j],a[j],6); j=(ker(C)+g).argsort(descending=True)[:2500]; Y,y=climb(C[j],g[j],3); C=torch.cat([C,A,Y]); g=torch.cat([g,a,y]); v=ker(C)+g; j=v.argsort(descending=True); r=j[16000:]; j=torch.cat([j[:16000],r[torch.randperm(len(r))[:9000]]]); mx=v[j[0]].item(); C,g=C[j],g[j]
        if it%200==0:
            w=ker(C)+g; m=C.min(1).values; s=' '.join('%g:%.2f'%(b,w[(m>=a)&(m<b)].max().item()) for a,b in ((0,.05),(.05,.3),(.3,1),(1,1.9),(1.9,2.1),(2.1,99)) if ((m>=a)&(m<b)).any()); print('%5.0fs it %d T %.3f max Phi %.3f bound on -G %.0f worst %s  max by smallest side < %s'%(time.time()-t0,it,T,mx,mx*tri,C[0].numpy().round(4),s),flush=True); torch.save({'L':L.detach(),'q':q,'mx':mx},tag+'.pt')
    v=ker(C)+g; l=T*torch.logsumexp(v/T,0); opt.zero_grad(); l.backward(); opt.step(); it+=1
