import sys,os; os.environ['CACHE']='/tmp/sigma15-native/pr2cache'; os.makedirs(os.environ['CACHE'],exist_ok=True); sys.path[:0]=['box/tab','lean/native/pairs']; sys.argv=['x','box/tab/g3']
import io,contextlib
with contextlib.redirect_stdout(io.StringIO()): import cost2
from cost2 import *
NS=np.load('box/tab/g3/NS.npy'); lev=np.maximum(np.load('box/tab/g3/lev.npy'),0); g=Grid(NS); K=g.K
def run(name,reg,pick,G=8):
    N0=h0_=N1=h1=0; once={}; use={}; jb=0
    for i in range(K):
        for j in range(i+1):
            r,s=NS[i],NS[j]
            if not reg(r,s): continue
            for new in (0,1):
                st=LAD[cls(r,s)][int(lev[i,j])] if not new else pick; f,na,nu,ns=st[:4]; mo=st[6]; h=st[9] if len(st)>9 else f
                q=nst(nu,ns,mo); J=q+(q-nst(nu,ns,'F') if mo=='A' else 0); t=T[max(na,512)]; N=g.count(f)[i]*g.count(h)[j]*(.5 if i==j and f==h else 1); c=N*(J*t[0]+t[1])/3.6e9
                if not new: N0+=N; h0_+=c
                else:
                    N1+=N; h1+=c; jb=J
                    for a,f_,ro in ((i,f,0),(j,h,1)):
                        k=(f_,a,ro); 
                        if k not in once: once[k]=g.count(f_)[a]*np.array(cellsec(NS[a],f_,na,nu,ns,mo,3 if NS[a]>4.05 else 6,q,J)).sum()/3600
                        use.setdefault(k,set()).add((j if ro==0 else i)*G//K)
    print('%s: pairs %.2f -> %.2f million; products %.0f -> %.0f h (%d jobs, %.2f ms per pair); cells once %.0f h, in %dx%d groups %.0f h'%(name,N0/1e6,N1/1e6,h0_,h1,jb,h1*3.6e6/N1,sum(once.values()),G,G,sum(v*len(use[k]) for k,v in once.items())),flush=True)
F=lambda f,na,h=None:(f,na,16,1,3,8,'F')+((6,8,h) if h else ())
DE=lambda r,s:s>=19.99; DD=lambda r,s:9.5<=s<19.99; DC=lambda r,s:r>=9.5 and s<9.5
run('both beyond 20, (.5, 4096)',DE,F(.5,4096)); run('the same with (.5, 2048)',DE,F(.5,2048)); run('the same with (.5, 1024)',DE,F(.5,1024))
run('both beyond 9.5, not both beyond 20, (.5, 1024)',DD,F(.5,1024)); run('smaller below 9.5, (1, 1024), .25 on it',DC,F(1,1024,.25))
