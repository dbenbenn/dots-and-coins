"""hardroots.py z0 z1 single n_uniform n_sing [seed]: a list of roots `k i2 i1` (hs = 7: slice k < 44, row i2 < 256, column i1 < 256) for the test of one z cell:
n_uniform uniform roots and n_sing roots next to the singular places: x on a lattice point (corners (0,0), (2,0), (1,1) of the domain),
x - w on a lattice point (J only: x = w + p), w near (2,0) (slice 0, when the cell is within .003 of z = 2); each singular root moved by -1..1 rows/columns."""
import sys,math,random
z0,z1=float(sys.argv[1]),float(sys.argv[2]); single=sys.argv[3]=='1'; nu,ns=int(sys.argv[4]),int(sys.argv[5]); R=random.Random(int(sys.argv[6]) if len(sys.argv)>6 else 1)
out=set(); L=[]
def add(k,i2,i1):
    if 0<=k<44 and 0<=i2<256 and 0<=i1<256 and (k,i2,i1) not in out: out.add((k,i2,i1)); L.append((k,i2,i1))
def root_of(x1,x2,k): add(k,min(255,int(256*x2))+R.randint(-1,1),min(255,int(128*x1))+R.randint(-1,1))
while len(L)<nu: add(R.randrange(44),R.randrange(256),R.randrange(256))
kinds=['x']+([] if single else ['y'])+(['w'] if min(abs(z0-2),abs(z1-2))<.003 else [])
tgt=len(L)+ns; tries=0
while len(L)<tgt and tries<100*ns:
    tries+=1; kind=R.choice(kinds); k=R.randrange(44)
    if kind=='x':
        c=R.choice([(0,0),(2,0),(1,1)]); root_of(c[0]+R.uniform(-.01,.01),c[1]+R.uniform(-.01,.01),k)
    elif kind=='w':
        add(0,R.randrange(256),R.randrange(256))
    else:
        psi=math.pi*(k+R.uniform(-.5,.5))/256; z=R.uniform(z0,z1); w=(z*math.cos(psi),z*math.sin(psi)/math.sqrt(3))
        c=[(w[0]+2*i+j,w[1]+j) for i in range(-2,3) for j in range(-2,3)]; c=[p for p in c if -.01<=p[0]<=2.01 and -.01<=p[1]<=1.01]
        if c: p=R.choice(c); root_of(p[0],p[1],k)
for k,i2,i1 in L: print(k,i2,i1)
