"""maj3q.py z Q M its: converged loss of the 3D majorant; last lift small. Also the size of |dH/dz|"""
import sys; sys.path.insert(0,'rotlat'); from maj3 import *; import time
z,Q,MM,its=float(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]); n=120 if Q<=24 else 160; na=max(180,3*MM); T=Tor(n,720); H=np.moveaxis(T.pairs(z,na,na),0,2)
m=mask2(n,Q)[:,:,None]&(np.arange(na//2+1)<=MM)[None,None]; t=time.time(); P,l,u=lift(H,m,its,1.9); print('z %.3f Q %g M %d its %d: loss %.3f (last lift %.3f) %.0fs'%(z,Q,MM,its,l,u,time.time()-t),end=' ')
for dz in (.0025,.005): H2=np.moveaxis(T.pairs(z+dz,na,na),0,2); d=H2-H; print('dz %.4f: mean |dH| %.3f mean pos %.3f'%(dz,abs(d).mean(),np.maximum(d,0).mean()),end='; ')
print()
