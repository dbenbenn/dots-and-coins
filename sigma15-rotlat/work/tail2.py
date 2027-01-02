"""tail2.py : S' majorants at |q| <= 40, 64, 80: loss, sup over ranges of r, phase-free envelope; the same for S'+B/2, S'+B, B"""
import sys; sys.path.insert(0,'rotlat'); from maj3 import *; import time
KN=-np.array([K[l][2] for l in range(3)])
def J0(x): return np.sqrt(2/np.pi/x)*(np.cos(x-np.pi/4)*(1-9/128/x**2)+np.sin(x-np.pi/4)/8/x)
n=int(sys.argv[2]); Q=float(sys.argv[1]); T=Tor(n,2880)
for nm,a,b in (("S'",aM,bN),("S'+B/2",aM,bN-KN/2),("S'+B",aM,bN-KN),("B",0*aM,-KN)):
    s=T.one(a,b); m=mask2(n,Q)[:,:n//2+1]; P,l,u=lift(s,m,1200); c=np.fft.fft2(P).real/n/n; x,y=qgrid(n); N=np.round(12*(x*x+y*y)).astype(int); sel=(N>0)&(N<=12*Q*Q); sh=np.unique(N[sel]); cs=np.bincount(np.searchsorted(sh,N[sel]),c[sel],len(sh)); k=2*np.pi*np.sqrt(sh/12)
    f=lambda r:c[0,0]+np.concatenate([J0(np.outer(b_,k)).dot(cs) for b_ in np.array_split(r,60)]); r1=np.arange(56,76,.005); r2=np.arange(100,110,.005); r3=np.arange(1000,1005,.005); env=lambda r:abs(cs).dot(np.sqrt(2/np.pi/k/r))
    v=f(r1); print('Q %g %s: lim %.3f loss %.3f shells %d sup 56-76 %.3f at %.2f, 100-110 %.3f, 1000-1005 %.3f; envelope over the mean at 56 %.2f 1000 %.2f'%(Q,nm,s.mean(),l,len(sh),v.max(),r1[v.argmax()],f(r2).max(),f(r3).max(),env(56),env(1000)),flush=True)
