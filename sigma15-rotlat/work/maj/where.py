"""where.py fit.npz: per cell the largest violations found by the last search and where they are (distances of x, x - w, w to the lattice)"""
from polish import *
Z=np.load(sys.argv[1]); p,g,nd=Z['p'],Z['g'],Z['z']; q=np.c_[p[:,:3],zof(nd,p)]; w=np.stack([q[:,3]*np.cos(q[:,2]),q[:,3]*np.sin(q[:,2])],1); dw=dlat(w); dx=dlat(q[:,:2]); dxw=dlat(q[:,:2]-w)
for k in range(len(nd)-1):
    s=np.flatnonzero(p[:,3]==k); o=s[np.argsort(-g[s])[:3]]; gs=g[s]
    print('%.5f left %.2f n>.3 %d'%(nd[k],min(Z['left'][k],Z['left'][k+1]),(gs>.3).sum()),' | '.join('g %.2f psi %.5f t %.2f dx %.4f dxw %.4f dw %.5f'%(g[i],p[i,2],p[i,4],dx[i],dxw[i],dw[i]) for i in o))
