"""tangroots.py z single n [seed]: roots `k i2 i1` from all slices at a double tangency: |w| = z (near 2) and N = 4 for a further partner.
a: x on a circle of radius 2 around a lattice point; b: x on |x| = 2 within .25 of w (the two refused roots, |x - w| = .17 and .11);
c (J only): x - w on a circle of radius 2 around a lattice point. n roots, equal shares, distinct."""
import sys,math,random
z=float(sys.argv[1]); single=sys.argv[2]=='1'; n=int(sys.argv[3]); R=random.Random(int(sys.argv[4]) if len(sys.argv)>4 else 1)
s3=math.sqrt(3); lat=[(2*i+j,s3*j) for i in range(-4,5) for j in range(-4,5)]
out=[]; seen=set(); kinds='ab' if single else 'abc'; t=0
while len(out)<n and t<10**7:
    t+=1; kd=kinds[len(out)%len(kinds)]; k=R.randrange(44); psi=math.pi*(k+R.uniform(-.5,.5))/256
    w=(z*math.cos(psi),z*math.sin(psi)); a=R.uniform(-math.pi,math.pi); p=R.choice(lat)
    if kd=='b': a=psi+R.uniform(-.125,.125); p=(0,0)
    x=(p[0]+2*math.cos(a),p[1]+2*math.sin(a))
    if kd=='c': x=(x[0]+w[0],x[1]+w[1])
    i1=math.floor(128*x[0]); i2=math.floor(256*x[1]/s3)
    if 0<=i1<256 and 0<=i2<256 and (k,i2,i1) not in seen: seen.add((k,i2,i1)); out.append((k,i2,i1))
for r in out: print(*r)
