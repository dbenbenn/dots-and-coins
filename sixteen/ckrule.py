"""ckrule.py: rule.py's value by the annealer's own code (0 steps) at several sample sizes against the feature computation, plus the same sets turned by random angles (value must not change)"""
import sys; f=sys.argv[1]; sys.argv=['x','q','16','0']
from rule import *
d=np.load(f); X=d['X'][np.argsort(d['G'])[:200:10]]; T=d['tab']; g=d['g']; fl=np.float32; B=run.basis('q',16); q=np.linalg.lstsq(B,T.T,rcond=None)[0].T; cc=const(16)
def viaC(X,S):
    C=chan(S,0.).astype(fl); setup(S); lib.channels(NC,P(np.ascontiguousarray(C))); lib.rule(NG,CF(GH),P(g.astype(fl)),len(FWT),NH,P(np.ascontiguousarray(FWT,fl))); return cc+1e4*anneal(X,T,7 if LOC else 6,0)[1]
def viaF(X): E=np.einsum('mcld,ld->mc',chist(X,B),q); return (cc+np.einsum('mwc,mc->mw',wts(X,g),E)).max(1)
ref=viaF(X); print('stored',np.sort(d['G'])[:200:10].round()); print('feat  ',ref.round())
for S in (512,2048,8192,32768): v=viaC(X,S); print('S',S,'max diff %.0f rms %.0f'%(abs(v-ref).max(),((v-ref)**2).mean()**.5))
for t in range(3): a=np.random.uniform(0,7); R=np.array([[np.cos(a),-np.sin(a)],[np.sin(a),np.cos(a)]]); v=viaF(X@R); print('turned %.2f'%a,'max diff %.0f'%abs(v-ref).max())
v=viaF(X*[1,-1]); print('mirror max diff %.0f'%abs(v-ref).max())
