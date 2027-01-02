"""jscan.py z.. : J(r,phi)=S'(|x|)+S'(|x-w|)+pairs over r in [56,RM], all angles, through Fourier-Bessel series (weak functional, smooth cutoff, no majorant)"""
import sys,os,time; sys.path.insert(0,'rotlat'); from tor_ import *; from maj3 import qgrid; import scipy.fft as F; from scipy.special import jv
RM=float(os.environ.get('RM','200')); QM=float(os.environ.get('QM','14')); n=120; na=96; T=Tor(n,720); W=6
def shells(n,QM):
    x,y=qgrid(n); N=np.round(12*(x*x+y*y)).astype(int); th=np.arctan2(y,x); sel=(N>0)&(N<=12*QM*QM); sh=np.unique(N[sel]); return N,th,sel,sh
N,th,sel,sh=shells(n,QM); k=2*np.pi*np.sqrt(sh/12); idx=np.searchsorted(sh,N[sel]); cut=np.clip(2-2*np.sqrt(N[sel]/12)/QM,0,1)   # taper
s=np.fft.fft2(T.one())/n/n; s0=s[0,0].real; cs=np.bincount(idx,(s[sel]*cut).real,len(sh))
Ts=Tor(240,1440); S0=Ts.one().mean()
rf=np.arange(50,RM+8,.01); Sf=S0+sum(jv(0,np.outer(rf[i::8],k)).dot(cs)*0 for i in ()) if 0 else S0+np.concatenate([jv(0,np.outer(b,k)).dot(cs) for b in np.array_split(rf,40)])
j=Sf[rf>=56].argmax(); print("S' limit %.3f sup %.3f at %.2f; beyond 70: %.3f, 100: %.3f, 150: %.3f"%(S0,Sf[rf>=56].max(),rf[rf>=56][j],*[Sf[rf>=a].max() for a in (70,100,150)]),flush=True)
MM=24; ms=np.arange(-MM,MM+1); r=np.arange(56,RM,.03); nph=96; ph=2*np.pi*np.arange(nph)/nph
B=[jv(m,np.outer(r,k)) for m in range(MM+1)]
for z in map(float,sys.argv[1:]):
    t=time.time(); H=T.pairs(z,na,na); L0=H.mean(); c=np.fft.fftn(H)/H.size; J=np.zeros((len(r),2*MM+1),complex)
    for a,m in enumerate(ms):
        cm=c[m%na][sel]*cut*np.exp(-1j*m*np.pi/na)*np.exp(1j*m*th[sel])*(1j)**m; C_=np.bincount(idx,cm.real,len(sh))+1j*np.bincount(idx,cm.imag,len(sh)); J[:,a]=B[abs(m)].dot(C_)*((-1)**abs(m) if m<0 else 1)
        if 1: J[:,a]+=c[m%na,0,0]*(m==0)
    Pj=(J@np.exp(-1j*np.outer(ms,ph))).real; r2=np.sqrt(r[:,None]**2+z*z-2*r[:,None]*z*np.cos(ph)); ok=r2>=56; tot=Pj+np.interp(r,rf,Sf)[:,None]+np.interp(r2,rf,Sf); tot[~ok]=-99
    lim=2*S0+L0; i=np.unravel_index(tot.argmax(),tot.shape); print('z %.3f limit %.2f sup J-lim %.3f at r %.2f phi %.2f (pairs there %.2f, sup pairs-lim %.2f, inf %.2f) | beyond 70 %.2f, 100 %.2f, 150 %.2f  %.0fs'%(z,lim,tot.max()-lim,r[i[0]],ph[i[1]],Pj[i]-L0,Pj.max()-L0,Pj.min()-L0,*[tot[r>=a].max()-lim for a in (70,100,150)],time.time()-t),flush=True)
