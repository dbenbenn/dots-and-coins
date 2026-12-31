"""pairs.py DM PN f na nu ns r/s r/s .. : mean/largest loss (over the angle) of single pairs, with the parts of the largest"""
import sys,os,time; os.environ['DM'],os.environ['PN']=sys.argv[1:3]; sys.path[:0]=['box/tab']; os.environ['CACHE']='/tmp/u/cache'; from gram import *
f=float(sys.argv[3]); sh=tuple(map(int,sys.argv[4:7])); PR=[tuple(map(float,x.split('/'))) for x in sys.argv[7:]]; t=time.time(); o=[]
for far in (0,1):
    Q=[p for p in PR if (max(p)>4)==bool(far)]; 
    if not Q: continue
    R=sorted({x for p in Q for x in p}); C=[cell(r,f*h0(r)) for r in R]; Z=Strings(C,*sh,far)
    for r,s in Q:
        _,P=Z.bound([R.index(r)],Z,[R.index(s)],parts=True); L=sum(P.values())[0,0]; k=int(L.argmax()); o.append('%g/%g:%.2f/%.1f(%s)'%(r,s,L.mean(),L.max(),' '.join('%.1f'%v[0,0,k] for v in P.values())))
print(' '.join(sys.argv[1:7]),'%.0fs'%(time.time()-t),' '.join(o),flush=True)
