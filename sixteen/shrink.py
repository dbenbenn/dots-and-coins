"""shrink.py TABLE: near-coincident points, double precision (tree.py's code, no regularization): groups of points shrunk by powers of ten; the value must tend to a limit that is not below the minimum."""
import sys, numpy as np
from base import const
from tree import W,S,ca,sa,cu,su,LAT,s as SV
from tree import S3
d=np.load(sys.argv[1]); T=d['tab']; n=16; rng=np.random.default_rng(5)
def inv(x,y):
    X=ca*x-sa*y; Y=sa*x+ca*y; m=np.zeros(S)
    b=np.rint(Y/S3); Y=Y-b*S3; X=X-b; X=X-2*np.rint(X/2)
    for p,q in LAT: a=X+p; c=Y+q; m=np.maximum(m,2*(cu*a+su*c)/(a*a+c*c))
    return m
def G(X):
    v=0
    for k in range(n):
        R=np.array([inv(*(X[j]-X[k])) for j in range(n) if j!=k]); M=(R<=1).sum(0)
        for l in range(12): v+=W[l]@T[l][M*32+(R<=SV[l]**-.5).sum(0)]
    return const(n)+v
E=[1e-1,1e-2,1e-3,1e-4,1e-6,1e-9]; print('scale',E)
Z=np.load('out/stress2.npz')['clumps']; low=9e9
for name in ['one clump','12+4','10+3+3','coincident set, split at random']+['random groups']*6+['worst tight sets of the pool']*3:
    e=rng.normal(0,1,(n,2)); r=[]
    if name=='random groups': C=rng.normal(0,1,(4,2))*np.exp(rng.uniform(np.log(.03),np.log(2))); g=rng.integers(0,4,n)
    if name[:5]=='worst': o=np.argsort(d['G']); X=d['X'][o]; D=np.linalg.norm(X[:,:,None]-X[:,None],axis=-1).max((1,2)); Y=X[D<.2][rng.integers(0,40)]; Y=Y-Y.mean(0)
    for h in E:
        X={'one clump':e*h,'12+4':np.r_[e[:12]*h,e[12:]*h+[.1,0]],'10+3+3':np.r_[e[:10]*h,e[10:13]*h+[.1,0],e[13:]*h+[0,.1]],'coincident set, split at random':Z+e*h}.get(name)
        if name=='random groups': X=C[g]+e*h
        if name[:5]=='worst': X=Y*h/.1
        r.append(G(X))
    low=min(low,*r); print('%-34s'%name,' '.join('%7.0f'%x for x in r),flush=True)
print('least',round(low))
