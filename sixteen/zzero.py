"""zzero.py SECONDS DMIN: best uniform quadratic bound (all rotations equal) for sets whose pair sum Z = sum g(r) e^{6 i phi} vanishes: what the case 'no preferred direction' of a proof with a steered weight has at its disposal."""
import sys; secs,dmin=float(sys.argv[1]),float(sys.argv[2]); sys.argv=['x','q','16','0']
import os; os.environ['NH']='1'; os.environ['LOC']='0'
from rule import *
d=np.load('out/R16d.npz'); g=d['g']; g=g/abs(g).max(); X=np.concatenate([d['X'][:300],np.load('out/s.1.npz')['X'][:300],np.load('out/m3.npz')['X']]); X=X[dm(X)>dmin]; n=16; rng=np.random.default_rng(3); B=run.basis('q',n); A,b=run.valid(B,n,50.); cc=const(n); fl=np.float32; aZ=lambda X:abs(zfeat(X)@g); end=time.time()+secs; Z0=.5
print('|Z| of the worst sets of the uniform bound:',np.sort(aZ(np.load('out/s.1.npz')['X'][:100]))[[0,25,50,75,99]].round(1),'(g scaled to maximum 1)')
P=X[aZ(X)<Z0]; F=np.zeros((0,NL,6)); setup(16384); F=hist(P)@B if len(P) else F; cur=np.load('out/s.1.npz')['tab'] if NL==24 else None; it=0; lpv=None
while time.time()<end:
    if len(P)>40: q,lpv=solveB(F,A,b,cc); cur=q@B.T
    elif cur is None: q,_=solveB(hist(X)@B,A,b,cc); cur=q@B.T
    C=chan(1024,(s0:=rng.uniform())).astype(fl); setup(1024,(s0,rng.uniform())); lib.channels(NC,P_(C) if False else C.ctypes.data_as(ctypes.c_void_p)); lib.rule(NG,CF(GH),g.astype(fl).ctypes.data_as(ctypes.c_void_p),len(FWT),NH,np.ascontiguousarray(FWT,fl).ctypes.data_as(ctypes.c_void_p)); lib.penalty(CF(.3))
    Z=mix(48,n,rng,X); 
    if len(P): k=np.argsort(cc+np.einsum('mld,ld->m',F,q) if len(P)>40 else np.zeros(len(P)))[:24]; Z[:len(k)]=P[k]+rng.normal(0,1,(len(k),n,2))*.01
    Z=Z[dm(Z)>dmin]; Z,_=anneal(Z,cur,6,1200,float(rng.choice([.01,.03])),1e-4,6.,int(rng.integers(1e6)),dmin); lib.penalty(CF(0.)); z=aZ(Z); ok=z<Z0; setup(16384); f=hist(Z[ok])@B; it+=1
    v=cc+(hist(Z[ok])*cur).sum((1,2)) if ok.any() else np.array([np.nan]); P=np.concatenate([P,Z[ok]]); F=np.concatenate([F,f]); print('it',it,'lp',lpv and round(lpv),'found %.0f'%np.nanmin(v),'kept',int(ok.sum()),'of',len(Z),'pool',len(P),flush=True); np.savez('out/zzero.npz',X=P)
