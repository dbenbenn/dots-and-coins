"""costsum.py files... : cost of part C from adapt.py (COMBO=1) samples. Per region: area / (step_r step_s) * bins * bands * 6 levels * 3 products of `cells` digits; 100 microseconds per 2048 digits of 20 bits (measured in Lean's kernel, 40,000-bit product), linear in the length.
Pairs with both distances below .3 are sampled log-uniformly. Standard error from the spread of the samples."""
import sys,numpy as np; E=[.002,.05,.3,1.5,4,9,14,28,55.9]; h0=lambda r:max(2e-4,.0216*r) if r<.3 else min(.0054*r,.016); D={}
for f in sys.argv[1:]:
    for l in open(f):
        w=l.split()
        if len(w)<8 or (w[5]!='none' and w[5].count(',')!=2): continue
        D.setdefault((int(w[0]),int(w[1])),[]).append((float(w[2]),float(w[3]),None if w[5]=='none' else tuple(float(x) for x in w[5].replace('x',',').split(','))))
T=V=N=P=0
for (i,j),v in sorted(D.items()):
    lg=i<=1; A=(np.log(E[i+1]/E[i])*np.log(E[j+1]/E[j]) if lg else (E[i+1]-E[i])*(E[j+1]-E[j]))*(.5 if i==j else 1); ns=8 if lg else 1; ok=[x for x in v if x[2]]; nf=len(v)-len(ok)
    c=np.array([A*(r*s if lg else 1)/(p[0]**2*h0(r)*h0(s)) for r,s,p in ok]); pr=np.array([p[2]*(p[3] if len(p)>3 else ns)*18 for *_,p in ok]); t=c*pr*np.array([p[1]/2048*1e-4/3600 for *_,p in ok]); T+=t.mean(); V+=t.var()/max(len(t)-1,1); N+=c.mean(); P+=(c*pr).mean()
    print('r in [%g,%g) s in [%g,%g): %3d samples, %d fail; cells %9.0f, hours %7.3f +- %.3f, median setting %s'%(E[i],E[i+1],E[j],E[j+1],len(v),nf,c.mean(),t.mean(),(t.var()/max(len(t)-1,1))**.5,tuple(np.median(np.array([p for *_,p in ok]),0))))
print('total: %.2g pairs of cells, %.2g products, %.0f +- %.0f CPU hours of products'%(N,P,T,V**.5))
