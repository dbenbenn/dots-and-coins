"""costtab.py DIR : cost table of program 3 per z cell from DIR/<z0>-0.out (slice 0) and DIR/<z0>-1.out (slices 1..43, uniform);
h/cell = 65536 (mean ms slice 0) + 43*65536 (mean ms rest); relative standard errors; share of time by kind in the rest: slices 1-5, Y (dY < .05), other"""
import sys,re,glob,math
def rd(f):
    return [(int(J),float(dy),int(b),int(ms),ok) for J,dy,ok,b,ms in re.findall(r'^J (\d+) i2 \d+ i1 \d+ dX \S+ dY (\S+) dW \S+: ok (\w+) boxes (\d+) .*? ms (\d+)',open(f).read(),re.M)]
def st(v): n=len(v); m=sum(v)/n; s=math.sqrt(sum((x-m)**2 for x in v)/max(1,n-1)); return m,(s/math.sqrt(n)/m if m>0 else 0)
tot=0
print('|z0|slice 0: n, fail, ms/root (rel err), h|rest: n, fail, ms/root (rel err), h|rest by kind: slices 1-5 / Y / other (% of rest time)|h/cell|')
for f0 in sorted(glob.glob(sys.argv[1]+'/*-0.out')):
    z=f0.rsplit('/',1)[1][:-6]; f1=f0[:-6]+'-1.out'
    try: A=rd(f0); B=rd(f1)
    except FileNotFoundError: continue
    if not A or not B or '^TOTAL' and 'TOTAL' not in open(f1).read(): continue
    m0,e0=st([a[3] for a in A]); m1,e1=st([b[3] for b in B]); h0=m0*65536/3.6e6; h1=m1*43*65536/3.6e6; tot+=h0+h1
    T=sum(b[3] for b in B) or 1; k1=sum(b[3] for b in B if b[0]//256<=5)/T; ky=sum(b[3] for b in B if b[0]//256>5 and b[1]<.05)/T
    print('|%s|%d, %d, %.0f (%.0f%%), %.1f|%d, %d, %.1f (%.0f%%), %.1f|%.0f / %.0f / %.0f|%.1f|'%(z,len(A),sum(a[4]!='true' for a in A),m0,100*e0,h0,len(B),sum(b[4]!='true' for b in B),m1,100*e1,h1,100*k1,100*ky,100*(1-k1-ky),h0+h1))
print('total %.0f h'%tot)
