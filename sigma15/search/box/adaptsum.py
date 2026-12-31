"""adaptsum.py files... : cost of part C from adapt.py samples: cells = region area / (step_r step_s), products = cells * bins * levels * 3, each product of `cells` digits (100 microseconds per 2048 digits of 20 bits, linear)"""
import sys,numpy as np; E=[.002,.05,.3,1.5,4,9,14,28,55.9]; h0=lambda r:max(2e-4,.0216*r) if r<.3 else min(.0054*r,.016); LV=[(4*2.**-j,min(16384,512*2**j),min(64,int(8*2**(j/2)))) for j in range(8)]; D={}
for f in sys.argv[1:]:
    for l in open(f):
        w=l.split()
        if len(w)<8: continue
        i,j,r,s,lev=int(w[0]),int(w[1]),float(w[2]),float(w[3]),int(w[4]); D.setdefault((i,j),[]).append((r,s,lev))
T=0
for (i,j),v in sorted(D.items()):
    ns=8 if i<=1 else 1; lg=i<=1          # small pairs were sampled log-uniformly
    A=(np.log(E[i+1]/E[i])*np.log(E[j+1]/E[j]) if lg else (E[i+1]-E[i])*(E[j+1]-E[j]))*(.5 if i==j else 1); u=[(A*(r*s if lg else 1)/(LV[min(l,7)][0]**2*h0(r)*h0(s)),LV[min(l,7)]) for r,s,l in v]
    cells=np.mean([c for c,_ in u]); hrs=np.mean([c*lv[2]*6*ns*3*lv[1]/2048*1e-4/3600 for c,lv in u]); T+=hrs
    print('r in [%g,%g) s in [%g,%g): %3d samples, levels 0-7,fail %s, cells %.0f, product hours %.3f'%(E[i],E[i+1],E[j],E[j+1],len(v),np.bincount([min(l,8) for *_,l in v],minlength=9),cells,hrs))
print('total product hours %.1f'%T)
