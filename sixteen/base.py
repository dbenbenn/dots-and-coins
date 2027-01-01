import numpy as np, ctypes, os, sys, json, time
H=os.path.dirname(os.path.abspath(__file__)); lib=ctypes.CDLL(H+'/h.so'); S3=3**.5; P=lambda a:a.ctypes.data_as(ctypes.c_void_p); CF=ctypes.c_float; CI=ctypes.c_int
sys.path.insert(0,H+'/../fifteen'); NL=int(os.environ.get('NL','12'))
SH=1+(np.arange(NL)+.5)/(3*NL)
def setup(S,sh=(0.,0.)):
    i=np.arange(S); a=2*np.pi*((i+.5)/S+sh[0]); u=(2*((i*0.6180339887498949+sh[1])%1)-1)*np.pi/6; hx=1/np.cos(u)**2; w=1/(3*NL)
    W=[np.zeros(S)]+[np.pi*np.clip((hx-(s-w/2))/w,0,1)*w for s in SH]; T=np.r_[1,SH**-.5]; f=np.float32
    lib.setup(S,NL+1,P(a.astype(f)),P(u.astype(f)),P(T.astype(f)),P(np.ascontiguousarray(np.array(W),f)))
def hist(X,perk=0):
    X=np.ascontiguousarray(X,float); m,n=X.shape[:2]; o=np.zeros((m,n,NL+1,1024) if perk else (m,NL+1,1024)); lib.hist(m,n,P(X),P(o),perk); return o[...,1:,:]*1e4
def cov(X,NA=180,NG=64):
    X=np.ascontiguousarray(X,float); o=np.zeros(len(X)); lib.cov(len(X),X.shape[1],P(X),P(o),NA,NG); return o*1e4
def anneal(X,tab,mode=0,steps=6000,t0=.01,t1=1e-4,R=5.,seed=0,dmin=0.):
    """tab: (NQ, NL, 1024); returns sets and energies in units 1 (add const/1e4)"""
    X=np.ascontiguousarray(X,float).copy(); tab=np.asarray(tab).reshape(-1,NL,1024); T=np.zeros((len(tab),NL+1,1024),np.float32); T[:,1:]=tab; e=np.zeros(len(X))
    lib.anneal(len(X),X.shape[1],P(X),P(e),len(tab),mode,P(T),steps,CF(t0),CF(t1),CF(R),seed,CF(dmin)); return X,e
def const(n): return (n*np.pi-(n-1)*2*S3)*1e4
def cells(n): return np.array([(M,N) for M in range(1,n) for N in range(M+1)])
def dm(X): return (np.linalg.norm(X[:,:,None]-X[:,None],axis=-1)+9*np.eye(X.shape[1])).min((1,2))
MM=np.arange(1024)//32; NN=np.arange(1024)%32; STEP=(NN>0)*1.
from lp15 import starts
