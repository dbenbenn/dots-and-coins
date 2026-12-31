"""nf.py n,nu,ns,f r,s ... : bound with the far rule (products with D dropped) and with the near rule: mean over the angle of main + loss, and the largest advantage of each"""
import sys; sys.path[:0]=['box/tab']; from gram import *; torch.set_num_threads(4); n,nu,ns=map(int,sys.argv[1].split(',')[:3]); f=float(sys.argv[1].split(',')[3])
for p in sys.argv[2:]:
    r,s=map(float,p.split(',')); c=[(x-h0(x)*f/2,x+h0(x)*f/2) for x in (r,s)]; o=[]
    for far in (0,1): Z=Strings(c,n,nu,ns,far,P=4,DM=6); M,L=Z.bound([0],Z,[1]); o.append((M[0,0].amax((0,1)),L[0,0]))
    (a,x),(b,y)=o; d=(b+y)-(a+x); print(p,'near %.2f (loss %.2f)  far %.2f (loss %.2f)  far - near: mean %.2f min %.2f max %.2f'%(float((a+x).mean()),float(x.mean()),float((b+y).mean()),float(y.mean()),float(d.mean()),float(d.min()),float(d.max())),flush=True)
