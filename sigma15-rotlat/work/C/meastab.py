"""meastab.py out-files: per z cell, statistics of the roots (base cells) of a measurement run of the Lean checker"""
import sys,re
for f in sys.argv[1:]:
    R=[]
    for l in open(f):
        if not l.startswith('J ') or ' ms ' not in l: continue
        g=lambda k: re.search(k+r' ([^ :]+)',l).group(1)
        R.append(dict(ok=g('ok')=='true',b=int(g('boxes')),ms=float(g('ms')),dX=float(g('dX')),dY=float(g('dY')),dW=float(g('dW')),J=int(g('J')),i2=g('i2'),i1=g('i1'),w=g('worst')))
    if not R: continue
    P=[r for r in R if r['ok']]; F=[r for r in R if not r['ok']]; b=sorted(r['b'] for r in P); n=len(b)
    ms=sum(r['ms'] for r in P)/max(1,n)
    top=sum(b[-max(1,n//100):])/max(1,sum(b))
    print('%s: roots %d, pass %d; boxes median %d mean %.1f, top1%% share %.2f; ms/root mean %.2f; per z cell (2.8M roots) %.1f h; failing %d'%(f.split('/')[-1],len(R),n,b[n//2],sum(b)/n,top,ms,2.8e6*ms/3.6e6,len(F)))
    for r in F: print('   FAIL J %d i2 %s i1 %s dX %.3f dY %.3f dW %.3f boxes %d worst %s'%(r['J'],r['i2'],r['i1'],r['dX'],r['dY'],r['dW'],r['b'],r['w']))
