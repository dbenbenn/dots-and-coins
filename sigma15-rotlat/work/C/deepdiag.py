"""deepdiag.py DEEPFILE single [k]: true H (hbrute, quadrature over directions) at the centers of the failing boxes of a DEEP dump of the
program-3 harness (PrOTy3, lines 'deep ... gap G ... Pc P Hc H ... FM x1 x2 w1 w2'); prints the k worst boxes by checker gap with
P (+eps, as checked), checker center Hc, true H, true margin P - H, and the point x, psi, z"""
import sys,numpy as np
sys.path.insert(0,__file__.rsplit('/',1)[0]); from hbrute import parts
S3=3**.5
L=[l.split() for l in open(sys.argv[1]) if l.startswith('deep')]; single=sys.argv[2]=='1'; k=int(sys.argv[3]) if len(sys.argv)>3 else 6
def g(l,key): return float(l[l.index(key)+1])
L.sort(key=lambda l:g(l,'gap'))
for l in L[:k]:
    i=l.index('FM'); x1,x2,w1,w2=map(float,l[i+1:i+5]); y=S3*x2; wy=S3*w2; psi=np.arctan2(wy,w1); z=np.hypot(w1,wy)
    p=parts(x1,y,psi,z,200000); H=p[0] if single else sum(p)
    print('kind %s h %s %s %s %s gap %.3f P %.3f Hc %.3f trueH %.3f (%.3f %.3f %.3f) P-H %.3f  x (%.6f, %.6f) psi %.6f z %.6f'%(l[1],l[7],l[8],l[9],l[10],g(l,'gap'),g(l,'Pc'),g(l,'Hc'),H,*p,g(l,'Pc')-H,x1,y,psi,z))
