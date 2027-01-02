"""costcmp.py BASE VAR... : paired comparison of harness outputs on the same roots (ms per root, boxes); h for the stratum = mean ms * 65536 * (1 if slice 0 file (-0.out) else 43) / 3.6e6"""
import sys,re
def rd(f): return {(J,a,b):(int(bx),int(ms)) for J,a,b,bx,ms in re.findall(r'^J (\d+) i2 (\d+) i1 (\d+) .*?boxes (\d+) .*? ms (\d+)',open(f).read(),re.M)}
B=rd(sys.argv[1]); w=1 if sys.argv[1].endswith('-0.out') else 43
for f in sys.argv[1:]:
    V=rd(f); k=[r for r in B if r in V]
    if not k: print(f,'no roots'); continue
    ms=sum(V[r][1] for r in k)/len(k); bx=sum(V[r][0] for r in k)/len(k)
    print('%-40s n %d  ms/root %.1f  boxes/root %.0f  h %.1f'%(f,len(k),ms,bx,ms*65536*w/3.6e6))
