"""meastab2.py out-files: hours per z cell from the total time of the passing roots (boxes x us/box of the TOTAL line minus the time of the failing roots); 2.9M roots per z cell (44 x 256 x 256)"""
import sys,re
for f in sys.argv[1:]:
    R=[];T=None
    for l in open(f):
        if l.startswith('TOTAL'): T=l
        if not l.startswith('J ') or ' ms ' not in l: continue
        g=lambda k: re.search(k+r' ([^ :]+)',l).group(1)
        R.append(dict(ok=g('ok')=='true',b=int(g('boxes')),ms=float(g('ms'))))
    if not R or T is None: print(f.split('/')[-1],'incomplete'); continue
    usb=float(re.search(r'us/box ([^ ]+)',T).group(1)); tot=sum(r['b'] for r in R)*usb/1000
    P=[r for r in R if r['ok']]; tf=sum(r['ms'] for r in R if not r['ok'])
    msr=(tot-tf)/len(P); b=sorted(r['b'] for r in P)
    print('%-34s pass %d/%d boxes mean %6.1f  us/box(all) %5.0f  ms/root %6.2f  h/cell %6.2f'%(f.split('/')[-1],len(P),len(R),sum(b)/len(b),usb,msr,44*65536*msr/3.6e6))
