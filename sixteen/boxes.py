"""boxes.py START.npz: cost of checking T3 >= u+u+u on boxes: slack at random 4-point configurations (measure of the 5-dim domain dr1 dr2 dr3 dtheta2 dtheta3), local slope, and the number of boxes integral dV / h^5, h = slack / (rate of change)."""
import sys; f=sys.argv[1]; sys.argv=['x','0',f]
from sur3 import *
x=np.load(f)['x']; settab(x); u=x[NP+NV+1:]; rng=np.random.default_rng(2); m=6000
sl=lambda X:climb(X,u,0,1)[1]
print('distance range | slack quantiles 1, 10, 50, 90 per cent | median change for moves of .01 | boxes for the easiest 50%, 90%, 99% of the volume')
E_=[0,.1,.5,2,4,8,12]
for a,b in zip(E_[:-1],E_[1:]):
    r=rng.uniform(0 if a==0 else 1e-3,b,(8*m,3)); r=np.sort(r,1); r=r[r[:,2]>a][:m]; frac=(1-(a/b)**3); t=rng.uniform(0,2*np.pi,(len(r),3)); X=np.stack([r*np.cos(t),r*np.sin(t)],2).reshape(-1,6); s=sl(X); d=.01*min(1,b/2); Y=X+d*rng.normal(0,1,X.shape)/2**.5; g=np.abs(sl(Y)-s)
    rate=np.maximum(g,np.median(g))/d; h=np.minimum(np.maximum(s,.02)/(2*rate),b/4); vol=b**3/6*frac*(2*np.pi)**2/2; ht=np.minimum(h[:,None]/np.maximum(r,1e-3),1.); dens=np.sort(1/(h**3*ht[:,1]*ht[:,2])); n=[vol*dens[:int(q*len(dens))].sum()/len(dens) for q in (.5,.9,.99)]
    print('%5.1f-%4.1f |'%(a,b),np.quantile(s,[.01,.1,.5,.9]).round(2),'| %.3f | %.1e  %.1e  %.1e'%(np.median(g),*n),flush=True)
