"""verify.py K fit.npz out.npz [n na]: thorough search of violations H - P in every cell: H - P on a fine grid (n x n in x, na/12 angles, shifted at random) at t = 0, 1/2, 1 of each cell,
the best points refined by local search (search of polish.py, with its own random candidates too); saves the points with gap > -.2 and prints per cell the largest gap"""
from polish import *
def dense(f2,K,nd,a,k,rg,top=1500):
    P_,G_=[],[]
    for t in (0.,.5,1.):
        z=nd[k]*(1-t)+nd[k+1]*t; o=rg.random(2); h=f2.H(z,o,K=='E'); v=f2.ev((1-t)*a[k]+t*a[k+1],o); g=(h-v).ravel(); i=np.argsort(-g)[:top]; q=f2.pts(z,o)[i]; P_.append(np.c_[q[:,:3],np.full(len(i),k),np.full(len(i),t)]); G_.append(g[i])
    return np.concatenate(P_),np.concatenate(G_)
def verify(f,K,nd,a,rg,n=216,na=624,log=print):
    f2=Fr(f.Q,f.M,n,na); out=[]; gm=[]
    for k in range(len(nd)-1):
        t0=time.time(); p,g=dense(f2,K,nd,a,k,rg); P_,g_,st=search(f,K,nd,a,rg,n=3000,keep=1500,steps=16,extra=p,cell=k); out.append(np.c_[P_,g_][g_>-.2]); gm.append(g_.max())
        if log: log('  cell %d [%.6f, %.6f]: grid max %.3f, after local search max %.3f, %d maxima > .1  %.0fs'%(k,nd[k],nd[k+1],g.max(),g_.max(),(g_>.1).sum(),time.time()-t0),flush=True)
    return np.concatenate(out),np.array(gm)
if __name__=='__main__':
    K,fn,out=sys.argv[1:4]; A=[int(x) for x in sys.argv[4:]]; Z=np.load(fn); f=Fr(n=N,na=NA); pts,gm=verify(f,K,Z['z'],list(Z['a']),np.random.default_rng(int(time.time())),*A); np.savez(out,p=pts[:,:5],g=pts[:,5],gm=gm,z=Z['z']); print('max per cell',gm.round(3))
