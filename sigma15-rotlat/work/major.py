"""major.py Q r0 [w]: LP: majorant P >= s' on the torus (grid), waves |q| <= Q, minimizing mean(P) + phase-free oscillation at distance r0"""
import sys,numpy as np,math,time; from scipy.optimize import linprog
s=np.load('/tmp/rl15/s2d.npy'); n=len(s); Q=float(sys.argv[1]); r0=float(sys.argv[2]); S3=3**.5
# X=(2u+v, s3 v); dual phases 2pi(i u + j v); |q|^2=(i/2)^2+((j-i/2)/s3)^2 (norm in cycles)
K=int(2*Q)+2; orb={}
for i in range(-K,K+1):
    for j in range(-2*K,2*K+1):
        N=round(4*3*((i/2)**2+((j-i/2)/S3)**2))   # 12|q|^2=3i^2+(2j-i)^2
        if 0<N<=12*Q*Q+1e-9: orb.setdefault(N,[]).append((i,j))
u=np.arange(n)/n
def sym(s):    # mean over the 12 symmetries of the lattice, in coordinates X = i e1 + j e2 (e1=(2,0), e2=(1,s3)): turn by 60: e1->e2, e2->e2-e1; reflection: e1->e1, e2->e1-e2
    I,J=np.meshgrid(range(n),range(n),indexing='ij'); t=0*s
    for f in range(2):
        a,b=(I,J) if f==0 else (I+J,-J)
        for k in range(6): t=t+s[a%n,b%n]; a,b=-b,a+b
    return t/12
s=sym(s); print('symmetrized: mean %.3f max %.2f min %.2f'%(s.mean(),s.max(),s.min()))
# split equal norms into true orbits by their values on random points
g=np.random.default_rng(0); 
def rotm(a):  # action on (i,j) of rotation by 60: q as vector
    return a
B=np.array([[2,1],[0,S3]]).T  # rows: X = u*(2,0)+v*(1,s3)
def qv(i,j): return np.array([i/2,(j-i/2)/S3])
orbs=[]
for N,l in sorted(orb.items()):
    l=set(l)
    while l:
        a=next(iter(l)); v=qv(*a); o=set()
        for k in range(6):
            c,s_=math.cos(k*math.pi/3),math.sin(k*math.pi/3)
            for f in (1,-1):
                w=np.array([c*v[0]-s_*f*v[1],s_*v[0]+c*f*v[1]]); i=round(2*w[0]); j=round(w[1]*S3+i/2); o.add((i,j))
        assert o<=l,(N,a,o); l-=o; orbs.append((math.sqrt(N/12),sorted(o)))
I,J=np.meshgrid(range(n),range(n),indexing='ij'); X=2*u[I]+u[J]; Y=S3*u[J]; 
Xr=X-2*np.round(X/2); 
sel=(Y>=-1e-9)&(X>=-1e-9)&(X<=1+1e-9)&(Y<=X/S3+1e-9)      # fundamental triangle 0,(1,0),(1,1/s3)
ui,vi=u[I[sel]],u[J[sel]]; b=s[sel]; A=np.stack([sum(np.cos(2*np.pi*(i*ui+j*vi)) for i,j in o) for _,o in orbs],1)
wt=np.array([len(o)*math.sqrt(1/(math.pi**2*q*r0)) for q,o in orbs]); m=len(orbs); lam=float(sys.argv[3]) if len(sys.argv)>3 else 1
t=time.time(); c=np.r_[1,lam*wt,lam*wt]; R=linprog(c,A_ub=-np.c_[np.ones(len(b)),A,-A],b_ub=-b,bounds=[(None,None)]+[(0,None)]*(2*m),method='highs-ipm')
x=R.x[1:1+m]-R.x[1+m:]; print('Q %g r0 %g: orbits %d points %d: mean loss %.3f, osc %.3f, sum %.3f (%.0fs)'%(Q,r0,m,len(b),R.x[0]-s.mean(),(abs(x)*wt).sum(),R.x[0]-s.mean()+(abs(x)*wt).sum(),time.time()-t))
