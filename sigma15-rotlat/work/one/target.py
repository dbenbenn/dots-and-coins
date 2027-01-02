"""target.py which Na a0 a1 tol lmin lmax ncones: a0,a1 in units of 1/64 -> /tmp/one/T{S,B}_Na_a0.npz"""
from cells_ import *; import time
wh,Na,a0,a1,tol,l0,l1,nc=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),float(sys.argv[5]),int(sys.argv[6]),int(sys.argv[7]),int(sys.argv[8]); a0*=Na//64; a1*=Na//64; NB=2*a1//3+2; T=np.full((a1-a0+1,NB+1),-1e9,np.float32); L=C.CDLL(H+'/libtarget.so'); L.target.restype=C.c_long; ring=np.zeros(8); t=time.time()
ev=L.target(wh,Na,NB,a0,a1,Pt(W),d(tol),l0,l1,nc,Pt(T),Pt(ring)); np.savez('/tmp/one/T%s_%d_%d.npz'%('SB'[wh],Na,a0*64//Na),T=T,Na=Na,a0=a0); print('SB'[wh],Na,'evals %.3g'%ev,'%.0fs'%(time.time()-t),'rings',ring.round(3))
