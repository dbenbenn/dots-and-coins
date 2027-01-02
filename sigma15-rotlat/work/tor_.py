"""tor.py: Python side of tor.cpp"""
import numpy as np,ctypes as C,os; H=os.path.dirname(os.path.abspath(__file__)); L=C.CDLL(H+'/libtor.so'); d=C.c_double; P=lambda a:a.ctypes.data_as(C.c_void_p)
q=np.load(H+'/../q15.npz')['q'].reshape(-1,6)[6:9]; aM=-(q[:,1]+q[:,3])*2/13; bN=(q[:,2]+q[:,4]+q[:,5])*2/13; K=np.stack([2*q[:,3],2*q[:,3]+q[:,4],2*(q[:,3]+q[:,4]+q[:,5])],1).copy()
class Tor:
    def __init__(s,n,nt): s.n,s.nt=n,nt; s.G=np.zeros((n*n,nt),np.float32); L.gtab(n,nt,P(s.G))
    def one(s,a=aM,b=bN): o=np.zeros((s.n,s.n)); a=np.array(a,float); b=np.array(b,float); L.one(s.n,s.nt,P(s.G),P(a),P(b),P(o)); return o
    def pairs(s,z,na,nk,parts=0): o=np.zeros(((3,) if parts else ())+(nk,s.n,s.n)); L.pairs(s.n,s.nt,P(s.G),d(z),na,nk,P(K),P(o),parts); return o
if __name__=='__main__':
    import time; t=time.time(); T=Tor(96,360); o=T.one(); print('S limit',o.mean(),'max',o.max(),time.time()-t); T2=Tor(192,720); o=T2.one(); print('S limit',o.mean(),'max',o.max(),time.time()-t)
    for z in (1.464,2.001): p=T.pairs(z,48,48,1); print(z,p.mean((1,2,3)),p.max((1,2,3)),p.min((1,2,3)),'%.1fs'%(time.time()-t))
