"""maj3p.py z : loss of majorants of the pair sum on torus x angle, spectrum |q|<=Q, |m|<=MM, and phase-free oscillation"""
import sys; sys.path.insert(0,'rotlat'); from maj3 import *; import time
z=float(sys.argv[1]); n=144; na=180; T=Tor(n,720); H=T.pairs(z,na,na); H=np.moveaxis(H,0,2)   # x,y,angle
print('z %.3f mean %.3f max %.2f min %.2f'%(z,H.mean(),H.max(),H.min()),flush=True); H0=H
for Q,MM in ((8,12),(12,24),(16,24),(16,48),(24,36),(24,60)):
    t=time.time(); m=mask2(n,Q)[:,:,None]&(np.arange(na//2+1)<=MM)[None,None]
    P,l,u=lift(H,m,60); c=abs(F.fftn(P,workers=W))/P.size; x,y=qgrid(n); a=np.hypot(x,y); w=c.sum(2); k=a>0; print('Q %d M %d: loss %.3f (last %.3f) phase-free at 56 %.2f 200 %.2f 1000 %.2f  %.0fs'%(Q,MM,l,u,*[(w[k]/np.sqrt(np.pi**2*a[k]*r)).sum() for r in (56,200,1000)],time.time()-t),flush=True)
