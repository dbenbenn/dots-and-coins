"""room.py T.pt : exact value -G per triangle (sampled rotations, 262144) of 15-point sets against the value with T: the pool, exact pieces of the lattice, and pieces turned / stretched a little. Negative = room for the certificate."""
import sys,itertools,os; a=sys.argv[:]; os.environ['TH']='6'; import numpy as np,torch; sys.path.insert(0,'.'); import lp; rng=np.random.default_rng(1); S3=3**.5
P0=np.concatenate([np.load(f)['X'] for f in ('q15.npz','run_u15.npz','run_w15_3.npz')]); D=np.linalg.norm(P0[:,:,None]-P0[:,None],axis=-1); mx=D.max((1,2)); P0=P0[mx<56]
A=np.array([(2*i+j,S3*j) for i in range(-8,9) for j in range(-8,9)],float); F={'pool':P0}
def comp(c): return A[np.argsort(((A-c)**2).sum(1)+1e-9*np.arange(len(A)))[:15]]
F['compact lattice pieces']=np.array([comp(rng.uniform(-1,1,2)) for _ in range(60)])
def grow(k):
    p=[(0,0)]; 
    while len(p)<15:
        b=np.array(p[rng.integers(len(p))] if rng.random()<k else p[-1]); s=A[(np.hypot(*A.T)>.1)&(np.hypot(*A.T)<2.01)]; q=tuple((b+s[rng.integers(6)]).round(9))
        if q not in p: p.append(q)
        elif rng.random()<.2: p=p[::-1]
    return np.array(p)
F['grown lattice pieces']=np.array([grow(k) for k in rng.uniform(0,1,200)]); 
for e in (-1e-2,-1e-3,1e-3,1e-2): F['grown, scaled by 1%+g'%e]=F['grown lattice pieces'][:80]*(1+e)
F['grown, noise .003']=F['grown lattice pieces'][:80]+rng.normal(0,.003,(80,15,2)); F['compact x sqrt3']=F['compact lattice pieces']*S3; F['compact x 2']=F['compact lattice pieces']*2
lp.setup(131072); q=np.load('q15.npz')['q'].reshape(-1); src=open('box/train2.py').read().split("if __name__=='__main__'")[0]; sys.argv=['x',a[1],'box/t0.pt','0','x']; g={}; exec(src,g); I=np.array(list(itertools.combinations(range(15),3)))
for k,X in F.items():
    ex=[]; 
    if k=='pool': v=np.load('/tmp/u/pool.npy') if os.path.exists('/tmp/u/pool.npy') else None
    if k=='pool': X=X[np.random.default_rng(0).permutation(len(X))[:150]]
    ex=-(lp.const(15)+lp.feat(X)@q)/455; d=np.linalg.norm(X[:,:,None]-X[:,None],axis=-1); Tr=np.stack([d[:,I[:,1],I[:,2]],d[:,I[:,0],I[:,2]],d[:,I[:,0],I[:,1]]],-1)
    with torch.no_grad(): t=torch.cat([g['lin'](r) for r in torch.tensor(Tr.reshape(-1,3)).clamp(min=1e-3).split(200000)]).numpy().reshape(len(X),-1).mean(1)
    i=t.argmax(); print('%-26s %5d sets: exact worst %.2f; with T worst %.2f (exact there %.2f); loss mean %.2f, largest %.2f'%(k,len(X),ex.max(),t.max(),ex[i],(t-ex).mean(),(t-ex).max()),flush=True)
