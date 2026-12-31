"""modes.py: how many angular modes do the pair averages need? The indicator of "partner at distance r reaches level s in direction u" as a function of the partner's angle:
energy beyond mode m, averaged over u. A pair average is a sum over modes of products of one-distance functions, and the tail is at most the mean of the two tails."""
import numpy as np
S3=3**.5; NA=8192; f=2*np.pi*np.arange(NA)/NA; U=(np.arange(48)+.5)/48*np.pi/6
lat=np.array([(2*a+b,S3*b) for a in range(-16,17) for b in range(-9,10)])
for s in (1.,1.03,1.1,1.25):
  for r in (.05,.3,1,2,3.46,5,8,12):
    t=lat[np.linalg.norm(lat,axis=1)<r+2.4]; X=np.stack([r*np.cos(f),r*np.sin(f)],1)[:,None]+t[None]; d=(X**2).sum(2); E=[]; m0=0
    for u in U: h=((2*(X@np.array([np.cos(u),np.sin(u)]))/d).max(1)<=s**-.5).astype(float); c=abs(np.fft.fft(h)/NA)**2; e=c[:NA//2+1].copy(); e[1:]*=2; E.append(e); m0+=h.mean()/48
    E=np.mean(E,0); T=E.sum()-np.cumsum(E); print('s %.2f r %5.2f mean %.3f | energy beyond mode 0 %.4f 8 %.4f 16 %.4f 32 %.4f 64 %.4f 128 %.4f'%(s,r,m0,*T[[0,8,16,32,64,128]]))
