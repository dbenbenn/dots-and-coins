"""mine.py T.pt CERT.pt OUT.hard.npz N SEED [ABOVE=-.5] : narrow maxima of Phi. Sides are drawn evenly by T CELL (narrow cells count as much as wide ones) or on a node (1e-7 to either side); a third of the triangles has its third side from an angle at a multiple of pi/1024. The best ones climb on a shrinking cloud that respects the scale of the cell; every maximum above ABOVE is written out as a training triangle."""
import sys,os,time; a_=sys.argv; import numpy as np,torch; torch.set_num_threads(int(os.environ.get('TH','8'))); os.environ['NODES']='old'; os.environ.setdefault('SLOSS','.5'); sys.argv=['x',a_[1],a_[2],'0','x']; q_={}; exec(open('box/train2.py').read().split("if __name__=='__main__'")[0],q_); ker,lin,NS=q_['ker'],q_['lin'],q_['NS']; t0=time.time()
N,AB=int(a_[4]),float(a_[6]) if len(a_)>6 else -.5; g=torch.Generator().manual_seed(int(a_[5])); ns=torch.tensor(np.asarray(NS,float)); K=len(ns)-1; W=ns[1:]-ns[:-1]
def F(R):
    with torch.no_grad(): R=R.float(); return torch.cat([ker(x)+lin(x) for x in R.split(8000)]) if len(R) else torch.zeros(0)
def ok(R): s=R.sort(1).values; return (s[:,0]>1e-3)&(s[:,2]<56)&(s[:,0]+s[:,1]>s[:,2]*(1+1e-6))
def side(n):
    k=torch.randint(0,K,(n,),generator=g); x=ns[k]+W[k]*torch.rand(n,generator=g).double(); e=torch.rand(n,generator=g)<.4; return torch.where(e,ns[k]+(2*torch.randint(0,2,(n,),generator=g)-1)*1e-7*(1+ns[k]),x).clamp(1e-3,56)
def draw(n):
    x,y=side(n),side(n); z=side(n); m=torch.rand(n,generator=g)<.34; t=torch.randint(1,1024,(n,),generator=g)*np.pi/1024; z=torch.where(m,(x*x+y*y-2*x*y*torch.cos(t)).clamp(min=0).sqrt(),z)
    f=torch.rand(n,generator=g)<.25; u=torch.randint(0,40,(n,),generator=g)-20; k=(torch.searchsorted(ns,x)-1+u).clamp(0,K-1); y=torch.where(f,ns[k]+W[k]*torch.rand(n,generator=g).double(),y); R=torch.stack([x,y,z],1); return R[ok(R)]
def scale(R): k=(torch.searchsorted(ns,R.contiguous())-1).clamp(0,K-1); return W[k]
best=[]; vb=[]; n=0
while n<N: R=draw(1000000); v=F(R); n+=len(R); j=(v>AB-.6).nonzero()[:,0]; j=j[v[j].topk(min(6000,len(j))).indices]; best.append(R[j]); vb.append(v[j])
R,v=torch.cat(best),torch.cat(vb); j=v.topk(min(15000,len(v))).indices; R,v=R[j],v[j]; plain=float(v[0]); t1=time.time()
for it in range(24):          # each point climbs by itself; one side, two sides or all move
    n=len(R); m=4; Q=R.repeat_interleave(m,0); s=scale(Q)*.7**(it%12); mv=(torch.rand(Q.shape,generator=g)<.6).double(); Q=Q+s*mv*torch.randn(Q.shape,generator=g).double(); o=ok(Q); w=torch.full((n*m,),-1e9); w[o]=F(Q[o]); w,i=w.view(n,m).max(1); up=w>v; R[up]=Q.view(n,m,3)[torch.arange(n),i][up]; v[up]=w[up]
    if it==11: j=(v>AB-.2).nonzero()[:,0]; R,v=R[j],v[j]
j=v>AB; R,v=R[j],v[j]; S=R.sort(1,descending=True).values; key=torch.round(S/.003).long(); o=v.argsort(descending=True); _,inv=torch.unique(key[o],dim=0,return_inverse=True); f=torch.full((int(inv.max())+1 if len(inv) else 0,),len(o)); f=f.scatter_reduce(0,inv,torch.arange(len(o)),'amin'); S,v=S[o][f],v[o][f]; o=v.argsort(descending=True); S,v=S[o],v[o]
print('%d drawn in %.0f s, largest %.3f; after climbing (%.0f s) %d spots above %g, %d above -.4, %d above -.3, largest %.3f'%(n if 0 else N,t1-t0,plain,time.time()-t1,len(v),AB,(v>-.4).sum(),(v>-.3).sum(),v[0] if len(v) else -9)); [print('  %.3f'%v[i],S[i].numpy().round(6)) for i in range(min(6,len(v)))]
if len(S): X=S.repeat(6,1); X[len(S):]+=scale(X[len(S):])*.03*torch.randn(len(X)-len(S),3,generator=g).double(); X=X[ok(X)]; np.savez(a_[3],C=X.float().numpy())
