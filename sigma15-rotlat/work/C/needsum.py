"""needsum.py FILES: per dump of proty3m (failing boxes at depth >= DD, DEEP lines with diag and FM centers): the height the checker needs
(max over failing boxes of Pc - gap, i.e. P + eps at the box plus the missing amount), and the extent of the failing boxes: max |x - corner|
(Cartesian, corner = nearest of (0,0), (2,0)) and max |psi| (radians), with the box count"""
import sys,math
S3=3**.5
for f in sys.argv[1:]:
    n=0; need=-1e9; rx=0; ps=0; P=None
    for l in open(f):
        if not l.startswith('deep') or ' gap ' not in l or ' FM ' not in l: continue
        t=l.split(); g=float(t[t.index('gap')+1])
        if g>=0 or g<-100: continue
        pc=float(t[t.index('Pc')+1]); i=t.index('FM'); x1,x2,w1,w2=map(float,t[i+1:i+5])
        n+=1; need=max(need,pc-g); P=pc if P is None else max(P,pc)
        cx=0 if x1<1 else 2; rx=max(rx,math.hypot(x1-cx,S3*x2)); ps=max(ps,abs(math.atan2(S3*w2,w1)))
    print('%s boxes %d need %.2f (P+eps up to %s) rx %.5f psi %.5f'%(f.rsplit('/',1)[-1],n,need,'%.2f'%P if P else '-',rx,ps))
