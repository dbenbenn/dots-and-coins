"""strcount.py samples : upper estimate of the DISTINCT strings behind the products: for every setting seen among the pairs of a region, all distance cells of the region, both partners"""
import sys,numpy as np; E=[.002,.05,.3,1.5,4,9,14,28,55.9]; h0=lambda r:max(2e-4,.0216*r) if r<.3 else min(.0054*r,.016); S={}
def act(nu,far): return sum((max(nb-2,0) if far else nb+min(nb,3)) for b in range(nu) for nb in [int(np.clip(np.ceil((1/np.cos(np.pi/6*(b+1)/nu)**2-1)*36-1e-9),0,12))])
cells=lambda i,f:sum(1/(f*h0(r))*(E[i+1]-E[i])/400 for r in np.linspace(E[i],E[i+1],400))
for l in open(sys.argv[1]):
    w=l.split()
    if len(w)<8 or int(w[0])>7 or w[5]=='none': continue
    p=[float(x) for x in w[5].split(',')]; p+=[1]*(4-len(p)); far=max(float(w[2]),float(w[3]))>4
    for i in (int(w[0]),int(w[1])): S.setdefault(i,set()).add((*p,far))
tot=dg=0
for i in sorted(S):
    a=b=0
    for f,na,nu,ns,far in S[i]: k=cells(i,f)*act(int(nu),far)*ns; a+=k; b+=k*na
    # one-setting minimum: the finest
    print('region %g-%g: %2d settings, %.2g (cell, bin, band, type) tuples, %.2g digits (x 5-6 kinds of strings)'%(E[i],E[i+1],len(S[i]),a,b)); tot+=a; dg+=b
print('total %.2g tuples = %.2g strings, %.2g digits; one byte each %.0f GB'%(tot,6*tot,6*dg,6*dg/1e9))
