"""wenv.py fit.npz z [n]: E near the W point: for x on an n x n grid of the cell of the lattice, max over psi in [0, 3e-3] (log grid) of Fp(x, w) (hp, 5760 directions) against P at psi = 0..3e-3; prints the worst gaps"""
from polish import *
K=sys.argv[4] if len(sys.argv)>4 else 'E'; Z=np.load(sys.argv[1]); z=float(sys.argv[2]); n=int(sys.argv[3]); nd=Z['z']; f=Fr(n=N,na=NA); a=list(Z['a']); k=int(np.searchsorted(nd,z,side='right')-1); k=min(k,len(nd)-2); t=(z-nd[k])/(nd[k+1]-nd[k])
ps=np.r_[0,np.geomspace(1e-8,3e-3,120)]; i,j=np.meshgrid(np.arange(n)+.5,np.arange(n)+.5,indexing='ij'); X=np.stack([2*i/n+j/n,S3*j/n],-1).reshape(-1,2)
p=np.array([[x[0],x[1],s,k,t] for x in X for s in ps]); q=np.c_[p[:,:3],zof(nd,p)]; h=hp(q,5760)[:,1 if K=='E' else 0].reshape(len(X),len(ps)); P_=Pat(f,a,p).reshape(len(X),len(ps))
e=h.max(1); gp=(h-P_).max(1); print('z %.6f cell %d t %.2f: max over psi of H - P: max %.2f, quantiles .5 .9 .99 %s; envelope of H: max %.2f mean %.2f; H at psi 1e-3 mean %.2f'%(z,k,t,gp.max(),np.quantile(gp,[.5,.9,.99]).round(2),e.max(),e.mean(),h[:,-20].mean()))
for u in np.argsort(-gp)[:5]: v=(h-P_)[u].argmax(); print('  x',X[u].round(3),'psi %.2e H %.2f P %.2f'%(ps[v],h[u,v],P_[u,v]))
