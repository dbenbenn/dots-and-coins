"""near.py R0...: does the cubic inequality survive if triples count only for partners within R0 of the base point?  On a pool (no new sets are searched, so the values are upper bounds).
phi = quadratic in (M,N) + cubic terms and quadratic terms in the near counts (Mn,Nn); valid for all 0<=Nn<=N, Nn<=Mn, N-Nn<=M-Mn, 1<=M<=15."""
import sys; import numpy as np, scipy.sparse as sp
from scipy.optimize import linprog
from base import const,S3
from tree import inv,s,W,S
L=12; n=16; D=[(m,k) for m in range(1,n) for k in range(m+1)]
ST=np.array([(M,N,a,b) for M in range(1,n) for N in range(M+1) for a in range(M+1) for b in range(max(0,N-(M-a)),min(a,N)+1) if M<=5 or (M in (6,8,11,15) and a in (0,1,2,3,4,6,8,11,15) )],float)
def B(M,N,a,b): M,N,a,b=[x/15 for x in (M,N,a,b)]; return np.stack([M*0+1,M,N,M*M,M*N,N*N,a,b,a*a,a*b,b*b,M*a,M*b,N*a,N*b,a*a*a,a*a*b,a*b*b,b*b*b],-1)
def feat(X,R0):
    o=np.zeros((L,19))
    for k in range(n):
        J=[j for j in range(n) if j!=k]; R=np.array([inv(*(X[j]-X[k])) for j in J]); nr=np.array([np.hypot(*(X[j]-X[k]))<=R0 for j in J]); C=R<=1; M=C.sum(0)*1.; a=C[nr].sum(0)*1.
        for l in range(L): A=R<=s[l]**-.5; o[l]+=W[l]@B(M,A.sum(0)*1.,a,A[nr].sum(0)*1.)
    return o
if __name__=='__main__':
    P=[]
    for f,m in (('c16',40),('r1q16',12),('q12',12),('m3',12),('ruled',12)): d=np.load('out/%s.npz'%f); v=d['v'] if 'v' in d.files else d['G']; i=np.argsort(v)[:m*3:3]; P+=list(d['X'][i])
    A=B(*ST.T); b=(ST[:,1]>0)*1.; cc=const(n)
    for R0 in map(float,sys.argv[1:]):
        F=np.array([feat(X,R0) for X in P]).reshape(len(P),-1)/1e3; U=sp.vstack([sp.hstack([sp.csr_matrix(-F),np.ones((len(F),1))]),sp.hstack([sp.block_diag([A]*L),sp.csr_matrix((L*len(A),1))])]).tocsr()
        r=linprog(np.r_[np.zeros(L*19),-1],A_ub=U,b_ub=np.r_[np.full(len(F),cc/1e3),np.tile(b,L)],bounds=[(-1e4,1e4)]*(L*19)+[(None,None)],method='highs-ipm'); print('R0 %.1f: value on the pool of %d sets <= %.0f'%(R0,len(P),-r.fun*1e3),flush=True)
