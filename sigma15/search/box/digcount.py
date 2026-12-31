"""how many digits are neither 0 nor 1, and how many boundary pieces (runs of such digits), per distance, direction bin and band; scaled to the C grid of buildR.py"""
import sys; sys.path.insert(0,'box'); import numpy as np,ctypes; from fastv import D_,P
def cnt(R,na,ns,nu=16):
    R=np.ascontiguousarray(R,float); nb=12*ns; buf=np.zeros((len(R),nb+1,na),np.float32); fr=np.zeros(len(R)); rn=np.zeros(len(R)); sh=np.zeros(len(R))
    for b in range(nu):
        D_.digits(len(R),P(R),ctypes.c_double(np.pi/6*b/nu),ctypes.c_double(np.pi/6*(b+1)/nu),na,nb,ctypes.c_double(1/36/ns),6,P(buf)); m=(buf>1e-6)&(buf<1-1e-6); fr+=m.sum((1,2)); rn+=(m&~np.roll(m,1,2)).sum((1,2)); sh+=m.any(1).sum(1)
    return fr,rn,sh
rng=np.random.default_rng(0); tot=np.zeros(3)
for nm,(a,b),n,na,ns in (('<.3',(.002,.3),210,1024,4),('.3-9',(.3,9),930,1024,1),('9-56',(9,56),1066,2048,1)):
    R=np.sort(rng.uniform(a,b,40)); c=[x.mean() for x in cnt(R,na,ns)]; t=np.array(c)*n; tot+=t; print('%s: per distance %.0f fractional digits, %.0f boundary pieces, %.0f (bin, cell) with any; times %d distances: %.2g, %.2g, %.2g'%(nm,*c,n,*t))
print('total: fractional digits %.2g, pieces %.2g, (bin, cell) %.2g'%tuple(tot))
