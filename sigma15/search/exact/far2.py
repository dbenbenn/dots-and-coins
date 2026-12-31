"""far2.py : G of the hybrid inequality on sets that are NOT connected by steps <= 4 (the triangle check does not know connectivity)"""
import sys; sys.path[:0]=['exact']; from far import *; rng=np.random.default_rng(3); np.set_printoptions(precision=0,suppress=True,linewidth=170)
def spread(m,L,dmin,clump):          # m clump centres at mutual distance >= dmin in a disk of radius L, clump sizes as even as possible, clump = offsets
    while True:
        c=[]; t=0
        while len(c)<m and t<4000:
            p=rng.uniform(-L,L,2); t+=1
            if np.hypot(*p)<L and all(np.hypot(*(p-x))>=dmin for x in c): c.append(p)
        if len(c)==m: break
    return np.array([c[i%m]+clump() for i in range(15)])
print('R0:                      ',RR)
for m,L in ((15,27),(8,27),(5,27),(4,27),(3,27),(2,27)):
    for nm,cl in (('single points or clumps 1e-2',lambda:rng.normal(0,.01,2)),('clumps .7',lambda:rng.normal(0,.7,2)),('clumps on the lattice',lambda:np.array([(0,0),(2,0),(1,S3),(-1,S3),(-2,0),(-1,-S3),(1,-S3)])[rng.integers(7)]*1.+rng.normal(0,.003,2))):
        X=np.array([spread(m,L,9,cl) for _ in range(120)]); v=G(X); print('%2d groups, %-30s'%(m,nm),'least G',v.min(0))
