"""scansum.py DIR : per cell and stratum (0 = slice 0, 1 = slices 1-43), per trigger variant: fail count, boxes/root, ms/root, h for the stratum"""
import sys,re,glob,collections
R=collections.OrderedDict()
for f in sorted(glob.glob(sys.argv[1]+'/*.out')):
    tag,s,v=f.rsplit('/',1)[1][:-4].split('-',2)
    t=open(f).read()
    if 'TOTAL' not in t: continue
    L=[(int(b),int(m),o) for o,b,m in re.findall(r'^J .*?: ok (\w+) boxes (\d+) .*? ms (\d+)',t,re.M)]
    n=len(L); R.setdefault((tag,s),[]).append((v,n,sum(l[2]!='true' for l in L),sum(l[0] for l in L)/n,sum(l[1] for l in L)/n))
for (tag,s),V in R.items():
    w=1 if s=='0' else 43
    print(tag,'slice0' if s=='0' else 'rest  ',' | '.join('%s: f%d %.0fbx %.1fms %.1fh'%(v,fl,bx,ms,ms*65536*w/3.6e6) for v,n,fl,bx,ms in V))
