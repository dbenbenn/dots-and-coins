"""gen.py: test series in floating point (majorants of maj3/jmaj) as integers in units 2^-24.
  one:  python3 rotlat/bes/gen.py one [Q n]         -> bes/data/one-{s,s2,s3,b}.txt   lines "N c", first line "0 c0"
  pair: python3 rotlat/bes/gen.py pair z [Q M its]  -> bes/data/pair-<z>.txt         lines "N m c", first line "0 0 c0" """
import sys,os,time; sys.path.insert(0,'rotlat'); import maj3; from maj3 import *; maj3.W=2
U=2**24; O='rotlat/bes/data/'
def one(Q=40,n=240):
    KN=-np.array([K[l][2] for l in range(3)]); T=Tor(n,1440)
    for nm,a,b in (("s",aM,bN),("s2",aM,bN-KN/2),("s3",aM,bN-KN),("b",0*aM,-KN)):
        s=T.one(a,b); m=mask2(n,Q)[:,:n//2+1]; P,l,u=lift(s,m,1500); c=np.fft.fft2(P).real/n/n; x,y=qgrid(n); N=np.round(12*(x*x+y*y)).astype(int); sel=(N>0)&(N<=12*Q*Q); sh=np.unique(N[sel]); cs=np.bincount(np.searchsorted(sh,N[sel]),c[sel],len(sh))
        open(O+'one-%s.txt'%nm,'w').write('0 %d\n'%np.ceil(c[0,0]*U)+''.join('%d %d\n'%(a,round(b*U)) for a,b in zip(sh,cs))); print(nm,'mean',s.mean(),'c0',c[0,0],'shells',len(sh),flush=True)
def pair(z,Q=24,MM=60,its=400):
    n=120; na=180; T=Tor(n,720); H=np.moveaxis(T.pairs(z,na,na),0,2); L0=H.mean(); P,l,u=lift(H,mask2(n,Q)[:,:,None]&(np.arange(na//2+1)<=MM)[None,None],its,1.9)
    c=np.moveaxis(np.fft.fftn(P)/P.size,2,0); x,y=qgrid(n); N=np.round(12*(x*x+y*y)).astype(int); th=np.arctan2(y,x); sel=(N>0)&(N<=12*Q*Q); sh=np.unique(N[sel]); idx=np.searchsorted(sh,N[sel]); f=open(O+'pair-%.6f.txt'%z,'w'); f.write('0 0 %d\n'%np.ceil(c[0,0,0].real*U)); im=0
    for m in range(MM+1):
        cm=c[m][sel]*np.exp(-1j*m*np.pi/na)*np.exp(1j*m*th[sel])*(1j)**m; C=np.bincount(idx,cm.real,len(sh))+1j*np.bincount(idx,cm.imag,len(sh)); im=max(im,abs(C.imag).max()); C=C.real*(2 if m else 1)
        f.write(''.join('%d %d %d\n'%(a,m,round(b*U)) for a,b in zip(sh,C)))
    print('pair %.6f lim %.3f loss %.3f c0 %.3f shells %d imag %.1e'%(z,L0,l,c[0,0,0].real,len(sh),im),flush=True)
if __name__=='__main__':
    t=time.time()
    if sys.argv[1]=='one': one(*map(int,sys.argv[2:4]))
    else: pair(float(sys.argv[2]),*map(int,sys.argv[3:6]))
    print('%.0fs'%(time.time()-t))
