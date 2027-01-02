"""ridge2.py K fit.npz out.npz h U z...: x-independent nonnegative ridge h k(psi) at psi = 0 mod 60 degrees added to the given nodes (out: those nodes only);
k = g(6 psi)^2, g = sum_{j <= 5} c_j cos(j u) with the least mean of k such that k >= 1 for |6 psi| <= U (m <= 60, m = 0 mod 6)."""
from polish import *
from scipy.optimize import minimize
def kco(U):
    u=np.linspace(0,U,80); C=np.cos(np.outer(u,np.arange(6))); r=minimize(lambda c: c[0]**2+.5*(c[1:]**2).sum(),np.r_[1.2,.8,.5,.3,.1,.05],constraints=[{'type':'ineq','fun':lambda c: C@c-1.005}],method='SLSQP'); return r.x
if __name__=='__main__':
    K,fn,out,h,U=sys.argv[1],sys.argv[2],sys.argv[3],float(sys.argv[4]),float(sys.argv[5]); zs=[float(x) for x in sys.argv[6:]]; Z=np.load(fn); f=Fr(n=N,na=NA); c=kco(U)
    kf=lambda ps: (np.cos(np.outer(6*ps,np.arange(6)))@c)**2
    gv=np.broadcast_to(h*kf(f.ps)[:,None,None],(len(f.ps),f.n,f.n)).astype(np.float32); ar=f.adj(np.ascontiguousarray(gv),(0.,0.))
    tp=np.c_[np.random.default_rng(1).random((200,2))*[2,S3],np.linspace(0,np.pi/3,200)]; err=abs(f.at(ar,tp)-h*kf(tp[:,2])).max()
    print('ridge h %.2f, |6 psi| <= %.3f (psi <= %.4f): mean %.4f, check %.1e, k at psi = .05 .1 .15: %s'%(h,U,U/6,ar[f.r0,0].real,err,np.round(h*kf(np.array([.05,.1,.15])),3)),flush=True)
    ix=[int(abs(Z['z']-z).argmin()) for z in zs]; assert abs(Z['z'][ix]-zs).max()<1e-6; a=Z['a'][ix].copy(); a+=ar[None]
    np.savez(out,a=a,z=Z['z'][ix],mean=Z['mean'][ix],allowed=Z['allowed'][ix],left=Z['left'][ix],p=np.zeros((0,5)),g=np.zeros(0),Q=np.full(len(ix),24),M=np.full(len(ix),60))
