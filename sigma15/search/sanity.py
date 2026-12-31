import numpy as np, time; import lp; from lp import *
# identity: sum_k |U_k| = (n-1) 2 sqrt3: here only the part beyond the unit circle plus the part inside, by fine levels
rng=np.random.default_rng(1); n=15; X=starts(12,n,rng)
S=16384; a,u=samples(S); hx=1/np.cos(u)**2; s=(np.arange(48)+.5)/36; W=np.pi*np.clip((hx-(s[:,None]-1/72))*36,0,1)/36; f=np.float32; T=(s**-.5).astype(f); W=W.astype(f)
lib.setup(S,48,P(a.astype(f)),P(u.astype(f)),P(T),P(np.ascontiguousarray(W))); o=np.zeros((12,48*6)); lib.feat(12,n,P(np.ascontiguousarray(X)),P(o),1); print('sum |U_k|',o.sum(1).round(3),'expected',(n-1)*2*S3)
# the old inequality is a special case: q = 1-M+N up to the cap; compare K part with ann's tables is left to the LP value
setup(8192); t=time.time(); F1=feat(X); print('feat',time.time()-t); setup(65536,(.3,.7)); F2=feat(X); print('noise of features, max per level term',abs(F1-F2).max(0).reshape(-1,6).round(1)[[1,5,6,10,17]])
