"""maj3.py: loss of band-limited majorants of s' (2D) and of the pair sum (3D: torus x angle), by repeated lifting; compare with the LP of major.py"""
import sys; sys.path.insert(0,'rotlat'); from tor_ import *; import scipy.fft as F,time; W=6
def qgrid(n): f=np.fft.fftfreq(n,1/n); I,J=np.meshgrid(f,f,indexing='ij'); return I/2,(J-I/2)/3**.5
def lift(H,mask,it=200,over=1.5):      # majorant with spectrum in mask
    axes=tuple(range(H.ndim)); e=0*H; mean=H.mean()
    for k in range(it):
        P=F.irfftn(F.rfftn(H+e,axes=axes,workers=W)*mask,s=H.shape,axes=axes,workers=W); d=H-P; e=np.maximum(e+over*d,0) if k<it-1 else e
    m=max(d.max(),0); return P+m,P.mean()+m-mean,m
def mask2(n,Q): x,y=qgrid(n); return (np.hypot(x,y)<=Q)
if __name__=='__main__':
    n=240; T=Tor(n,1440); s=T.one(); print('mean %.3f max %.2f'%(s.mean(),s.max()))
    for Q in (8,16,24,32,40):
        t=time.time(); m=mask2(n,Q)[:,:n//2+1]; P,l,u=lift(s,m,1500); c=abs(np.fft.fft2(P))/n/n; x,y=qgrid(n); a=np.hypot(x,y); z=a>0; print('Q %d: loss %.3f (last lift %.3f), sum|c| %.2f, phase-free osc at 56: %.2f, 200: %.2f, 1000: %.2f  %.0fs'%(Q,l,u,c[z].sum(),*[(c[z]/np.sqrt(np.pi**2*a[z]*r)).sum() for r in (56,200,1000)],time.time()-t),flush=True)
