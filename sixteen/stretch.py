"""stretch.py: (a) exact covering measure (share of the positions, in %) with the lattice stretched by L (disks stay unit disks), on the worst 16-point sets;
(b) idea 5: two points at distance d count as one point with a disk of radius 1-d: loss of the 15-point bound, from the exact dependence of the gap on the radius."""
import numpy as np, glob
S3=3**.5; NA,NG=120,56
g=(np.arange(NG)+.5)/NG; U,V=np.meshgrid(g,g); SX=(2*U+V).ravel(); SY=(S3*V).ravel(); AL=(np.arange(NA)+.5)/NA*np.pi/3
def share(X,L):
    X=X/L; r=0
    for a in AL:
        c,s=np.cos(a),np.sin(a); ok=np.ones(NG*NG,bool)
        for x,y in X:
            px=c*x-s*y+SX; py=s*x+c*y+SY; b=np.rint(py/S3); m=9.
            for e in (-1,0,1): yy=py-(b+e)*S3; xx=px-(b+e); xx=xx-2*np.rint(xx/2); m=np.minimum(m,xx*xx+yy*yy)
            ok&=m<1/L**2
            if not ok.any(): break
        r+=ok.mean()
    return 100*r/NA
P=[]
for f in ('ex16','c16','r1q16','rwd','ruled'):
    d=np.load('out/%s.npz'%f); o=np.argsort(d['G'])[:9:3]; P+=[(f,d['X'][i]) for i in o]
LS=[1,1.002,1.005,1.01,1.02,1.05]; print('stretch      ',LS)
for f,X in P: print('%-8s'%f,' '.join('%6.2f'%share(X,L) for L in LS),flush=True)
