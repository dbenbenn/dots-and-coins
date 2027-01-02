"""core.py: majorants of the pair terms, trigonometric polynomials |q| <= Q, m <= M in (x, psi), invariant under the group of order 12 (turns by 60 degrees and the reflection acting on x and psi together).
Coefficients: a[r, m] for representatives r of the orbits of frequencies, P = Re sum_q sum_m c(q,m) e(q.x) exp(i m psi), a = c exp(i m (th_q + pi/2)); a(Rq) = a(q), a(refl q) = conj a(q)."""
import sys,os,time; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))+'/../C')
import numpy as np,scipy.fft as F; from loss2 import L2,P as ptr,d,hc,hp
W=int(os.environ.get('OMP_NUM_THREADS','2')); S3=3**.5; C64=np.complex64
def tol(t): L2.setO(d(1.),d(t))
tol(1e-3)
def Hpt(p,single,t=None):
    """H (three corners) or one corner at points (x, y, psi, z); upper bound with quadrature error about tol"""
    if t: tol(t)
    p=np.ascontiguousarray(np.asarray(p,float)); o=np.zeros((len(p),8)); L2.hcell(len(p),ptr(p),d(1e-9),d(1e-9),d(1e-9),d(.01),int(single),ptr(o))
    if t: tol(1e-3)
    return o[:,5] if single else o[:,0]
class Fr:
    """frequencies, orbits, transforms on the grids n x n x na (na divisible by 12; psi in the first twelfth, x everywhere)"""
    def __init__(s,Q=24,M=60,n=144,na=480):
        s.Q,s.M,s.n,s.na=Q,M,n,na; r=int(2*Q)+2; I,J=np.meshgrid(np.arange(-r,r+1),np.arange(-r,r+1),indexing='ij'); I,J=I.ravel(),J.ravel(); qx,qy=I/2,(J-I/2)/S3; k=np.hypot(qx,qy)<=Q+1e-9; s.I,s.J=I[k],J[k]; s.q=np.stack([qx[k],qy[k]],1)
        s.a=s.I.copy(); s.b=2*s.J-s.I; s.N=3*s.a**2+s.b**2; ix={(u,v):t for t,(u,v) in enumerate(zip(s.a,s.b))}; nq=len(s.a); g=np.zeros((12,nq),int); u,v=s.a,s.b
        for t in range(6): g[t]=[ix[y] for y in zip(u,v)]; g[t+6]=[ix[y] for y in zip(u,-v)]; u,v=(u-v)//2,(3*u+v)//2      # q = (a/2, b/(2 S3)); turn by 60 degrees
        s.g=g; rep=g.min(0); s.reps=np.unique(rep); pos={t:i for i,t in enumerate(s.reps)}; nr=len(s.reps); s.ri=np.zeros(nq,int); s.cj=np.zeros(nq,bool)
        for t in range(11,-1,-1): s.ri[g[t][s.reps]]=np.arange(nr); s.cj[g[t][s.reps]]=t>=6
        s.G=g[:,s.reps]; s.th=np.arctan2(s.q[:,1],s.q[:,0]); s.m=np.arange(M+1); s.ph=np.exp(-1j*np.outer(s.th+np.pi/2,s.m)).astype(C64); s.ps=(np.arange(na//12)+.5)*2*np.pi/na; s.E=np.exp(1j*np.outer(s.m,s.ps)).astype(C64); s.nrm=n*n*(na//12); s.i0=int(np.flatnonzero(s.N==0)[0]); s.r0=int(s.ri[s.i0])
        s.Hf=s.J>=0; h=s.Hf; s.hi=(s.I[h]%n,s.J[h]); s.wt=np.bincount(s.ri,minlength=nr)  # half plane of rfft2
        s.neg=np.array([ix[(-x,-y)] for x,y in zip(s.a,s.b)])
    def mask(s,Q,M): return ((s.N[s.reps]<=12*Q*Q+1e-6)[:,None]&(s.m<=M)[None]).astype(np.float32)
    def slices(s,ps):
        """the same grids in x at other angles psi (weight of a point as in the full grid)"""
        import copy; o=copy.copy(s); o.ps=np.asarray(ps,float); o.E=np.exp(1j*np.outer(s.m,o.ps)).astype(C64); return o
    def sym(s,a): z=a[s.r0].copy(); a[s.r0]=np.where(s.m%6==0,z.real,0); return a
    def full(s,a):
        c=a[s.ri]; c[s.cj]=np.conj(c[s.cj]); return c*s.ph
    def ev(s,a,o=(0.,0.)):
        """values on the grid shifted by o: [psi, i, j]"""
        f=s.full(a)@s.E; f=(f+np.conj(f[s.neg]))/2; h=s.Hf; f=f[h]*np.exp(2j*np.pi*(s.I[h]*o[0]+s.J[h]*o[1])/s.n).astype(C64)[:,None]; B=np.zeros((s.n,s.n//2+1,len(s.ps)),C64); B[s.hi]=f; return F.irfft2(B.transpose(2,0,1),s=(s.n,s.n),axes=(1,2),workers=W)*np.float32(s.n*s.n)
    def adj(s,E,o=(0.,0.)):
        """orthogonal projection of the values E (continued by symmetry) to the polynomials"""
        B=F.rfft2(E,axes=(1,2),workers=W); f=np.zeros((len(s.a),len(s.ps)),C64); h=s.Hf; f[h]=B[:,s.hi[0],s.hi[1]].T*np.exp(-2j*np.pi*(s.I[h]*o[0]+s.J[h]*o[1])/s.n).astype(C64)[:,None]; l=~h; f[l]=np.conj(f[s.neg[l]])
        c=(f@np.conj(s.E).T)*np.conj(s.ph)*np.where(s.m>0,2,1).astype(np.float32)/np.float32(s.nrm); a=c[s.G[:6]].sum(0)+np.conj(c[s.G[6:]].sum(0)); return s.sym((a/12).astype(C64))
    def pts(s,z,o=(0.,0.)):
        n=s.n; k,i,j=np.meshgrid(s.ps,np.arange(n)+o[0],np.arange(n)+o[1],indexing='ij'); return np.stack([2*i/n+j/n,S3*j/n,k,0*i+z],-1).reshape(-1,4)
    def H(s,z,o,single,t=None):
        p=s.pts(z,o)
        return Hpt(p,single,t).astype(np.float32).reshape(len(s.ps),s.n,s.n)
    def at(s,a,p):
        """values at points (x, y, psi)"""
        c=s.full(a); p=np.asarray(p,float); v=np.zeros(len(p))
        for b in np.array_split(np.arange(len(p)),max(1,len(p)//1000)): X=np.exp(2j*np.pi*(p[b,:2]@s.q.T)).astype(C64); v[b]=np.einsum('iq,iq->i',X,np.exp(1j*np.outer(p[b,2],s.m)).astype(C64)@c.T).real
        return v
    def adjpt(s,p,e):
        """projection of sum_i e_i delta(p_i), with the weight of one grid point (n n na/12 points of the grid)"""
        c=np.zeros((len(s.a),s.M+1),C64)
        for b in np.array_split(np.arange(len(p)),max(1,len(p)//1000)): X=np.exp(-2j*np.pi*(p[b,:2]@s.q.T)).astype(C64); c+=(X*e[b][:,None].astype(np.float32)).T@np.exp(-1j*np.outer(p[b,2],s.m)).astype(C64)
        c=c*np.conj(s.ph)*np.where(s.m>0,2,1).astype(np.float32)/np.float32(s.nrm); a=c[s.G[:6]].sum(0)+np.conj(c[s.G[6:]].sum(0)); return s.sym((a/12).astype(C64))
    def shells(s,a): sh=np.unique(s.N[s.N>0]); return sh,np.stack([np.bincount(np.searchsorted(sh,s.N[s.reps]*(s.N[s.reps]>0)+(s.N[s.reps]==0)*sh[0]),(a[:,m].real*s.wt)*(s.N[s.reps]>0),len(sh)) for m in s.m])
if __name__=='__main__':
    f=Fr(); print(len(f.a),'frequencies',len(f.reps),'orbits'); r=np.random.default_rng(1); a=f.sym((r.normal(size=(len(f.reps),61))+1j*r.normal(size=(len(f.reps),61))).astype(C64)); 
    # stabilizers: project once
    a=f.adj(f.ev(a)); t=time.time(); v=f.ev(a,(.3,.7)); t1=time.time(); b=f.adj(v,(.3,.7)); print('ev %.3fs adj %.3fs'%(t1-t,time.time()-t1),'adj(ev) = id:',abs(a-b).max(),abs(a).max())
    p=r.random((300,3))*[2,2,6]; c,s=.5,S3/2; w=f.at(a,p); pr=np.stack([c*p[:,0]-s*p[:,1],s*p[:,0]+c*p[:,1],p[:,2]+np.pi/3],1); print('turn',abs(f.at(a,pr)-w).max(),'reflection',abs(f.at(a,p*[1,-1,-1])-w).max(),'size',abs(w).max()); P=f.pts(1.,(.3,.7)); i=r.integers(0,len(P),300); print('grid = points',abs(f.at(a,P[i])-v.ravel()[i]).max())
    e=r.normal(size=300); E=0*v; np.add.at(E.reshape(-1),i,e.astype(np.float32)); print('adjpt = adj',abs(f.adj(E,(.3,.7))-f.adjpt(P[i],e)).max(),abs(f.adjpt(P[i],e)).max())
    pz=np.c_[p,np.full(300,2.003)]; prz=np.c_[pr,np.full(300,2.003)]; h=Hpt(pz,0,2e-5); print('H: turn',abs(Hpt(prz,0,2e-5)-h).max(),'reflection',abs(Hpt(pz*[1,-1,-1,1],0,2e-5)-h).max(),'single',abs(Hpt(prz,1,2e-5)-Hpt(pz,1,2e-5)).max(),abs(Hpt(pz*[1,-1,-1,1],1,2e-5)-Hpt(pz,1,2e-5)).max())
    t=time.time(); h=f.H(2.003,(0.25,.25),0); print('H grid %.1fs'%(time.time()-t),h.mean())
