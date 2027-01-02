"""conv_.py: Python side of conv.cpp"""
import numpy as np,ctypes as C,os; H=os.path.dirname(os.path.abspath(__file__)); L=C.CDLL(H+'/libconv.so'); d=C.c_double; Pt=lambda a:a.ctypes.data_as(C.c_void_p)
qI=np.array([[2096774,-2246580,2247096,149772,-136502,-13442],[2086700,-2235806,2244471,149054,-131722,-19065],[1811272,-1940687,2107429,129379,-105062,-48137]])/2**21
aM=-(qI[:,1]+qI[:,3])*2/13; bN=(qI[:,2]+qI[:,4]+qI[:,5])*2/13; kN=np.array([172,1733,23820])/2**20; W=np.concatenate([aM,bN])
def box(X,h1,h2,tol,lmin,lmax,which): X=np.ascontiguousarray(X,float); o=np.zeros((len(X),4)); st=np.zeros(17); L.run(Pt(W),Pt(kN),Pt(X),C.c_long(len(X)),d(h1),d(h2),d(tol),lmin,lmax,which,Pt(o),Pt(st)); return o,st
def brute(X,nt): X=np.ascontiguousarray(X,float); S=np.zeros(len(X)); B=S.copy(); L.br(Pt(W),Pt(kN),Pt(X),C.c_long(len(X)),C.c_long(nt),Pt(S),Pt(B)); return S,B
def tri(n,seed=0,x0=1/64): r=np.random.default_rng(seed); X=r.random((4*n+100,2)); X[:,1]/=3; X=X[(3*X[:,1]<=X[:,0])&(X[:,0]>x0)]; return X[:n]
