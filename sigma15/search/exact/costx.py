"""costx.py files of fitx.py : CPU hours of kernel products for all pairs of distance cells. Products per bin as in box/recount.py: per active string 5 for losses + corners for the main part.
Kernel: RF: beyond it only the 10 bands of N N' (pair.py, far=True). 60 + .1 * cells microseconds per string product (32-bit slots, measured 2026-12-26 with distinct factors)."""
import sys,numpy as np; E=[.002,.05,.3,1.5,4,9,14,28,55.9]; h0=lambda r:max(2e-4,.0216*r) if r<.3 else min(.0054*r,.016); D={}; act={}
RF=float(__import__('os').environ.get('RF','99'))
def prods(nu,cn,far=False):
    if (nu,cn,far) not in act:
        z=0
        for b in range(nu): nb=int(np.clip(np.ceil((1/np.cos(np.pi/6*(b+1)/nu)**2-1)*36-1e-9),0,12)); z+=(5+cn)*(max(nb-2,0) if far else 2*min(nb,3)+max(nb-3,0))
        act[nu,cn,far]=z
    return act[nu,cn,far]
for f in sys.argv[1:]:
    for l in open(f):
        w=l.split()
        if len(w)<8 or int(w[0])>7: continue
        D.setdefault((int(w[0]),int(w[1])),[]).append((float(w[2]),float(w[3]),None if w[5]=='none' else tuple(float(x) for x in w[5].split(','))))
T=V=N=P=0; nf=0; miss=[]
for i in range(8):
    for j in range(i+1):
        v=D.get((i,j),[]); ok=[x for x in v if x[2]]; nf+=len(v)-len(ok)
        if not ok: miss.append((i,j)); continue
        lg=i<=1; A=(np.log(E[i+1]/E[i])*np.log(E[j+1]/E[j]) if lg else (E[i+1]-E[i])*(E[j+1]-E[j]))*(.5 if i==j else 1); c=np.array([A*(r*s if lg else 1)/(p[0]**2*h0(r)*h0(s)) for r,s,p in ok]); pr=c*np.array([prods(int(p[2]),1,max(r,s)>RF)*(p[3] if len(p)>3 else 1) for r,s,p in ok]); t=pr*np.array([(60+.1*p[1])*1e-6/3600 for *_,p in ok])
        N+=c.mean(); P+=pr.mean(); T+=t.mean(); V+=t.var()/max(1,len(t)-1); print('(%d,%d) %3d samples %d fail: %8.0f cells, %6.2f h, settings %s'%(i,j,len(v),len(v)-len(ok),c.mean(),t.mean(),' '.join(','.join('%g'%x for x in p) for *_,p in ok[:4])))
print('total %.2g pairs of cells, %.2g products, %.0f +- %.0f CPU hours; failed %d; regions without a sample %s'%(N,P,T,V**.5,nf,miss))
