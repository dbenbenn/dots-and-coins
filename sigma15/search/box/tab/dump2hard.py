"""dump2hard.py OUT.hard.npz NS.npy DUMP... : unresolved boxes of bbt/thint (DUMP=FILE) -> training triangles. Those with two sides within 1e-9 of violating the triangle inequality are pulled inside.
Sides within 2e-4 of an edge of a T cell or of an eighth of one are also put 1e-9 before and behind the edge (raises jump there, and S is steep up to 2)."""
import sys,itertools,numpy as np
NS=np.load(sys.argv[2]); E=np.unique(np.concatenate([NS[:-1]+k*np.diff(NS)/8 for k in range(8)]+[NS[-1:]]))
C=np.concatenate([np.loadtxt(f).reshape(-1,3) for f in sys.argv[3:]]); C=C[(C>0).all(1)]; X=[C]; U=np.unique(C.round(7),axis=0)
for c in U[:40000]:
    o=[]
    for x in c: e=E[np.abs(E-x).argmin()]; o.append([x]+([e-1e-9,e+1e-9] if abs(e-x)<2e-4 else []))
    X.append(np.array(list(itertools.product(*o))))
C=np.concatenate(X); s=np.sort(C,1); m=s[:,2]>s[:,0]+s[:,1]; s[m,2]=s[m,0]+s[m,1]; C=s[:,[2,1,0]]
np.savez(sys.argv[1],C=C); print(len(C),'triangles,',m.sum(),'moved to flat')
