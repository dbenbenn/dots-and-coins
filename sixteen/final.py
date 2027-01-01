"""final.py T.npz: the final triangle inequality on fresh rotation samples: least value on its pool, violations of the triple bound found by a long fresh climb (value at other samples), crude and per-set effect."""
import sys; f=sys.argv[1]; sys.argv=['x','0',f]
from sur3 import *
d=np.load(f); x=d['x']; X=d['X']; Tb,v0,u=unpack(x); v,_=value(X,x); i=np.argsort(v)[:200]; setup(131072,(.37,.61)); h=hist(X[i]); w=const(n)+setrows(h,rowsX(X[i]))@x; print(f,'pool %.0f, fresh samples %.0f'%(v.min(),w.min()))
rng=np.random.default_rng(77); settab(x); Q,o=climb(np.r_[triples(30000,rng,X),d['Y'][rng.integers(0,len(d['Y']),6000)]],u,120,5); k=np.argsort(o)[:300]; print('long climb: worst %.3f, below -.01: %d of %d'%(o.min(),(o<-.01).sum(),len(o)))
# largest total violation inside actual sets: sum over all base points and triples of the negative parts
IDX=np.array([(k,a,b,c) for k in range(n) for a in range(n) for b in range(a) for c in range(b) if k not in (a,b,c)]); t=[]
for z in i[:12]: q=X[z]; S_=climb(np.concatenate([q[IDX[:,j]]-q[IDX[:,0]] for j in (1,2,3)],1),u,0,1)[1]; t.append(np.minimum(S_,0).sum())
print('violations summed inside the 12 worst sets: largest %.1f'%min(t))
