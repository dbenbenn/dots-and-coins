"""one_means.py k n : band means kappa*int_band E[M], E[N] (units of G, 1e4) at a grid of distances, part k of n -> /tmp/rl15/om_k.npz (last row: equidistribution)"""
import sys; k,n=int(sys.argv[1]),int(sys.argv[2]); sys.path.insert(0,'rotlat'); from far import *; torch.set_num_threads(2)
rs=np.unique(np.r_[np.geomspace(.0005,.3,40),np.arange(.3,6,.01),np.arange(6,56,.05),np.arange(56,120,.04)])[k::n]; Z=Q_(1<<17); I=torch.nn.functional.one_hot(Z.l,12).to(D)*Z.w[:,None]; o=[]
def f(x): M_,N=Z.MN(x); return np.stack([(I*M_[:,None]).sum(0).numpy(),(I*N[:,None]).sum(0).numpy()])
o=[f(Z.rot(r,0)) for r in rs]; os.makedirs('/tmp/rl15',exist_ok=True); np.savez(f'/tmp/rl15/om_{k}.npz',r=rs,o=np.array(o),inf=f(Z.X),A=I.sum(0).numpy())
