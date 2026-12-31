"""phi.py: everything in Phi_T except the kernels, from tables without sampling noise. one_side(R): the part of a side; c1(n): the constant; TT: T + raise by lookup."""
import numpy as np,ctypes,torch,os
from fastv import D_,P,q12
n=15; tri=n*(n-1)*(n-2)/6; S3=3**.5
def one_side(R,nu=64,na=4096,ns=2,K=2):
    R=np.ascontiguousarray(R,float); nb=12*ns; o=np.zeros(len(R)); w0=0.
    for part in np.array_split(np.arange(len(R)),max(1,len(R)//1500)):
        r=np.ascontiguousarray(R[part]); buf=np.zeros((len(r),nb+1,na),np.float32)
        for b in range(nu):
            u0,u1=[np.pi/6*(b+e)/nu for e in (0,1)]; hx=1/np.cos((u0+u1)/2)**2; D_.digits(len(r),P(r),ctypes.c_double(u0),ctypes.c_double(u1),na,nb,ctypes.c_double(1/36/ns),K,P(buf)); m=buf.mean(2,dtype=float)
            for l in range(nb):
                W=np.pi*np.clip((hx-1-l/36/ns)*36*ns,0,1)/36/ns*1e4/nu; q=q12[l//ns]; o[part]+=W*(m[:,0]*(q[1]+q[3])+m[:,l+1]*(q[2]+q[4]+q[5]))
    return -2*o/(n-2)
def c1(nu=64,ns=2):
    z=0
    for b in range(4096):
        hx=1/np.cos(np.pi/6*(b+.5)/4096)**2
        for l in range(12*ns): z+=np.pi*np.clip((hx-1-l/36/ns)*36*ns,0,1)/36/ns*1e4/4096*q12[l//ns][0]
    return -((n*np.pi-(n-1)*2*S3)*1e4+n*z)/tri
def grid(NS,SP,extra=()):
    g=np.unique(np.r_[np.arange(.001,.1,1/8192),np.arange(.1,1,1/4096),np.arange(1,10.2,1/2048),np.arange(10.2,56,1/128),56.]); g=g[np.abs(g[:,None]-np.array(SP)).min(1)>1.5e-7]; return np.unique(np.r_[g,NS,extra])
