"""validc.py: sanity of the cubic inequality: for a set that no turned copy covers every valid table must give G <= 0. Maximize G over all valid cubics for the 37-point set (numpy code of tree.py, independent of h.cpp)."""
import numpy as np, re
from scipy.optimize import linprog
from base import const
from tree import inv,s,W,S
def run(X,deg=3,skip=0):
    n=len(X); ex=[(a,b) for a in range(deg+1) for b in range(deg+1-a)]; F=np.zeros((12,len(ex))); m0=0.; st=0.
    for k in range(n):
        R=np.array([inv(*(X[j]-X[k])) for j in range(n) if j!=k]); M=(R<=1).sum(0); m0+=(M==0).mean()
        for l in range(12):
            N=(R<=s[l]**-.5).sum(0); st+=W[l]@(N>0)
            for i,(a,b) in enumerate(ex): F[l,i]+=W[l]@((M/(n-1.))**a*(N/(n-1.))**b)
    C=np.array([(M,N) for M in range(1,n) for N in range(M+1)]); A=np.array([(C[:,0]/(n-1.))**a*(C[:,1]/(n-1.))**b for a,b in ex]).T; v=0
    for l in range(12): r=linprog(-F[l]/1e3,A_ub=A,b_ub=(C[:,1]>0)*1.,bounds=[(-1e5,1e5)]*len(ex),method='highs'); v-=r.fun*1e3
    return const(n)+v,const(n)+st,m0
if __name__=='__main__':
    v=[float(x) for x in re.findall(r'-?\d+\.\d+(?:e-?\d+)?',open('../sigmafree/nolattice/37.txt').read())]; X=np.array(v[:74]).reshape(37,2)
    for deg in (2,3): print('37 points in no copy, degree',deg,': best G %.0f, exact covering measure %.1f, share of rays with M=0 %.2g'%run(X,deg)); 
    print('same, shrunk to 60 %% (coverable): best G %.0f exact %.0f M=0 %.2g'%run(X*.6))
