"""tight clusters: full value per triangle (no kernels) with -v and the side term at several tile sizes, against the exact -G/455"""
import sys; sys.path[:0]=['box','.']; import numpy as np,torch,itertools; from fastv import gram; import phi
sys.argv=['x','15']; from lpfine import fsetup,ffeat; from lp import const; torch.set_num_threads(10); n=15
q0=np.load('q15.npz')['q'].reshape(-1,6)[-12:].ravel(); rng=np.random.default_rng(1); R=np.r_[.002,.005,.01,.02,.05,.1,.2]
print('side term S(r) at r =',R)
for nu,ns,K in ((64,2,2),(128,2,2),(64,8,2),(64,32,4),(192,32,4),(512,16,4)): print('  bins %3d bands x%2d K%d'%(nu,ns,K),phi.one_side(R,nu,1024,ns,K).round(3),'const %.3f'%phi.c1(nu,ns),flush=True)
P=np.concatenate([np.load(f)['X'] for f in ('q15.npz','run_u15.npz','run_w15_3.npz')]); D=np.linalg.norm(P[:,:,None]-P[:,None],axis=-1); mx=D.max((1,2)); mn=(D+9*np.eye(15)).min((1,2)); P=P[(mx<.1)&(mn>2e-4)]
bd=fsetup(32768); G=const(n)+ffeat(P,bd)@q0; w=np.argsort(G)[:3]; X=P[w]; print('exact -G/455',(-G[w]/455).round(3),'diameters',mx[(mx<.1)&(mn>2e-4)][w].round(4))
k=np.arange(512)
for nu,ns,K in ((64,2,2),(64,8,2),(64,32,4),(160,24,4)):
    out=[]
    for x in X:
        d=x[:,None]-x[None]; r=np.hypot(d[...,0],d[...,1]); iu=np.triu_indices(15,1); rs=r[iu]; S=phi.one_side(rs,nu,1024,ns,K).sum(); C=gram(rs,512,nu,1024,ns,K).numpy(); at={}; [at.update({(i,j):m,(j,i):m}) for m,(i,j) in enumerate(zip(*iu))]; v=0
        for a in range(15):
            for i,j in itertools.combinations([z for z in range(15) if z!=a],2):
                c=np.clip(np.dot(x[i]-x[a],x[j]-x[a])/(r[a,i]*r[a,j]),-1,1); v+=(C[:,at[a,i],at[a,j]]*np.cos(k*np.arccos(c))).sum()
        out.append(phi.c1(nu,ns)+(S*13+v)/455)
    print('assembled, bins %d bands x%d:'%(nu,ns),np.round(out,3),flush=True)
