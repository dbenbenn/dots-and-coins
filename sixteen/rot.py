"""rot.py FILE N COUNT: G as a function of the rotation (every single rotation must give G <= 0 for a set that no copy covers): mean, maximum, first Fourier mode in 6 alpha"""
import numpy as np, sys, ctypes
from base import *
f=np.load(sys.argv[1]); X=f['X']; m=int(sys.argv[2]); tabf=np.load(sys.argv[3]) if len(sys.argv)>3 else None
q=np.load('../fifteen/run_w16s.npz')['q'].reshape(-1,6)[6:]; B=np.stack([MM*0+1,MM,NN,MM*MM,MM*NN,NN*NN],1); T=q@B.T
if tabf is not None: T=tabf['tab']
V=f['v'] if 'v' in f.files else f['G'] if 'G' in f.files else const(16)+f['F']@f['q']
X=X[np.argsort(V)][:m*5:5]; NA=60; S=2048; a=(np.arange(NA)+.5)/NA*np.pi/3; R=np.zeros((len(X),NA)); fl=np.float32; w=1/(3*NL)
i=np.arange(S); 
for j,al in enumerate(a):       # fixed rotation: all directions u in [0, 2 pi): by the sixfold symmetry use u in the sector and rotations al + pi/3 z
    u=(2*((i*0.6180339887498949)%1)-1)*np.pi/6; A=al+np.pi/3*(i%6); hx=1/np.cos(u)**2
    W=[np.zeros(S)]+[np.pi*np.clip((hx-(s-w/2))/w,0,1)*w for s in SH]; TT=np.r_[1,SH**-.5]
    lib.setup(S,NL+1,P(A.astype(fl)),P(u.astype(fl)),P(TT.astype(fl)),P(np.ascontiguousarray(np.array(W),fl))); R[:,j]=const(X.shape[1])+(hist(X)*T).sum((1,2))
F=R@np.exp(-6j*a[:,None]*np.arange(4))/NA
for r,c in zip(R,F): print('mean %.0f  max %.0f  min %.0f  |mode 1,2,3| %s'%(r.mean(),r.max(),r.min(),abs(2*c[1:]).round()))
