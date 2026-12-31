"""costr.py R0 files : like costx.py, only pairs with both distances <= R0"""
import sys,numpy as np; src=open('exact/costx.py').read(); R0=float(sys.argv[1]); fs=sys.argv[2:]; sys.argv=['x']; exec(src.split("T=V=N=P=0")[0]); sys.argv=['x']+fs
D={}
for f in fs:
    for l in open(f):
        w=l.split()
        if len(w)<8 or int(w[0])>7 or w[5]=='none' or max(float(w[2]),float(w[3]))>1.25*R0: continue
        D.setdefault((min(int(w[0]),4),min(int(w[1]),4)),[]).append((float(w[2]),float(w[3]),tuple(float(x) for x in w[5].split(','))))
T=0
for i in range(5):
    for j in range(i+1):
        a,b=(E[i],min(E[i+1],R0) if i<4 else R0),(E[j],min(E[j+1],R0) if j<4 else R0); v=D.get((i,j),[]); A=(a[1]-a[0])*(b[1]-b[0])*(.5 if i==j else 1)
        if not v: print((i,j),'no sample'); continue
        lg=i<=1; A=np.log(a[1]/a[0])*np.log(b[1]/b[0])*(.5 if i==j else 1) if lg else A
        t=[A*(r*s if lg else 1)/(p[0]**2*h0(r)*h0(s))*prods(int(p[2]),1)*(60+.1*p[1])*1e-6/3600 for r,s,p in v]; T+=np.mean(t); print((i,j),len(v),'samples %.2f h'%np.mean(t))
print('R0 %.1f: %.0f CPU hours'%(R0,T))
