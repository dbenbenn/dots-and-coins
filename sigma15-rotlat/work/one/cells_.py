"""cells_.py: Python side of cells.cpp; test against tor_.py"""
import numpy as np,ctypes as C,os,sys; H=os.path.dirname(os.path.abspath(__file__)); Lc=C.CDLL(H+'/libcells.so'); d=C.c_double; Pt=lambda a:a.ctypes.data_as(C.c_void_p); Lc.cell.restype=C.c_long; Lc.grid.restype=C.c_long; Lc.gridp.restype=C.c_long
qI=np.array([[2096774,-2246580,2247096,149772,-136502,-13442],[2086700,-2235806,2244471,149054,-131722,-19065],[1811272,-1940687,2107429,129379,-105062,-48137]])/2**21
aM=-(qI[:,1]+qI[:,3])*2/13; bN=(qI[:,2]+qI[:,4]+qI[:,5])*2/13; kN=np.array([172,1733,23820])/2**20; W=np.concatenate([aM,bN,kN])
def cell(x,y,h1,h2,tolS=1e-3,tolB=1e-4,lmax=12): o=np.zeros(2); n=Lc.cell(d(x),d(y),d(h1),d(h2),Pt(W),d(tolS),d(tolB),lmax,Pt(o)); return o[0],o[1],n
def grid(Na,Nb,tolS=1e-3,tolB=1e-4,lmax=12): S=np.zeros((Na,Nb),np.float32); B=S.copy(); n=Lc.grid(Na,Nb,Pt(W),d(tolS),d(tolB),lmax,Pt(S),Pt(B)); return S,B,n
