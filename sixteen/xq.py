"""xq.py N HOURS [POOL...]: best inequality with a general pair kernel B(d_j,d_l) in the depths of two partners (x.cpp), same cost class as the proof for 15.
env: NL levels in the gap (12), LOW levels below the circle (0), DMIN, SEED, TAG, S, STEPS, HS, NMAX (largest number of partners the kernel must allow; n-1)"""
import numpy as np, ctypes, os, sys, json, time
from scipy.optimize import linprog
from lp15 import starts
E=os.environ.get; H=os.path.dirname(os.path.abspath(__file__)); lib=ctypes.CDLL(H+'/x.so'); S3=3**.5; P=lambda a:a.ctypes.data_as(ctypes.c_void_p); CF=ctypes.c_float
NL,LOW=int(E('NL','8')),int(E('LOW','0')); NB=NL+1; w=1/(3*NL)   # bins: number of levels inside the hexagon in this direction
LV=np.r_[(np.arange(LOW)+.5)/max(LOW,1),1.,1+(np.arange(NL)+.5)*w]; D=len(LV)+1; DC=LOW+1; VAL=np.r_[np.zeros(DC),np.arange(NL+1)*w]
NF=1+D+D*(D+1)//2; TR=np.triu_indices(D)
def setup(S,sh=(0.,0.)):
    i=np.arange(S); a=2*np.pi*((i+.5)/S+sh[0]); v=2*((i*0.6180339887498949+sh[1])%1)-1; u=v*np.pi/6; hx=1/np.cos(u)**2; f=np.float32
    cap=(LV[None]<hx[:,None]).sum(1).astype(np.int32); b=(cap-DC).astype(np.int32)
    lib.setup(S,D,NB,P(a.astype(f)),P(u.astype(f)),P((LV**-.5).astype(f)),P(cap),P(b))
def feat(X): X=np.ascontiguousarray(X,float); o=np.zeros((len(X),NB*NF)); lib.feat(len(X),X.shape[1],P(X),P(o)); return o*np.pi*1e4
def unpack(q):
    q=q.reshape(NB,NF); A=q[:,1:1+D]; B=np.zeros((NB,D,D)); B[:,TR[0],TR[1]]=q[:,1+D:]; B[:,TR[1],TR[0]]=q[:,1+D:]; return q[:,0],A,B
def anneal(X,q,steps,t0,t1,R,seed,dmin):
    c,A,B=unpack(q); X=np.ascontiguousarray(X,float).copy(); e=np.zeros(len(X)); f=np.float32
    lib.anneal(len(X),X.shape[1],P(X),P(e),P(np.ascontiguousarray(A*np.pi,f)),P(np.ascontiguousarray(B*np.pi,f)),steps,CF(t0),CF(t1),CF(R),seed,CF(dmin)); return X
def row(h): h=np.asarray(h,float); m=np.outer(h,h); np.fill_diagonal(m,h*(h-1)/2); return np.r_[1,h,m[TR]]
def val(h): return VAL[np.nonzero(h)[0].max()]
def separate(q,b,nmax,starts_,seed,K=60):
    c,A,B=unpack(q); Db=DC+b+1; o=np.zeros((K,Db),np.int32); v=np.zeros(K); k=lib.separate(Db,P(np.ascontiguousarray(A[b,:Db])),P(np.ascontiguousarray(B[b,:Db,:Db])),ctypes.c_double(c[b]),P(VAL),DC,nmax,starts_,seed,K,P(o),P(v)); return np.hstack([o[:k],np.zeros((k,D-Db),np.int32)]),v[:k]
def const(n): return (n*np.pi-(n-1)*2*S3)*1e4
def dm(X): return (np.linalg.norm(X[:,:,None]-X[:,None],axis=-1)+9*np.eye(X.shape[1])).min((1,2))
class Cuts:
    def __init__(s,nmax):
        s.n=nmax; s.H=[{} for _ in range(NB)]
        for b in range(NB):
            for d in range(DC,DC+b+1):
                for e in range(d+1):
                    for (x,y) in ((1,0),(1,1),(2,0),(2,1),(1,2),(1,nmax-1),(nmax,0),(3,0),(1,4),(4,0)):
                        if x+y<=nmax: h=np.zeros(D,int); h[d]+=x; h[e]+=y; s.H[b][tuple(h)]=1
    def mats(s): return [(np.array([row(h) for h in H]),np.array([val(h) for h in H])) for H in s.H]
def solve(F,cc,cuts,q0box=20.,rounds=12,seed=0,verbose=0):
    """max t s.t. cc + F q >= t, phi_q <= val on all multisets (cut generation)"""
    import scipy.sparse as sp
    m=len(F)
    for r in range(rounds):
        M=cuts.mats(); A=sp.block_diag([a for a,_ in M]).tocsr(); b=np.concatenate([v for _,v in M])
        U=sp.vstack([sp.hstack([sp.csr_matrix(-F/1e3),np.ones((m,1))]),sp.hstack([A,sp.csr_matrix((A.shape[0],1))])]).tocsr()
        R=linprog(np.r_[np.zeros(NB*NF),-1],A_ub=U,b_ub=np.r_[np.full(m,cc/1e3),b],bounds=[(-q0box,q0box)]*(NB*NF)+[(None,None)],method='highs-ipm')
        if R.x is None: print('LP',R.message); return None,None,None
        q=R.x[:-1]; t=-R.fun*1e3; new=0; worst=0
        for b in range(NB):
            o,v=separate(q,b,cuts.n,3000,seed+r)
            for h,x in zip(o,v):
                if x>1e-7: worst=max(worst,x); k=tuple(int(z) for z in h); new+=k not in cuts.H[b]; cuts.H[b][k]=1
        if verbose: print('   round',r,'t %.1f'%t,'new',new,'viol %.2g'%worst,flush=True)
        if worst<1e-5: break
    # repair: lower c by the remaining violation
    q=q.reshape(NB,NF).copy()
    for b in range(NB): o,v=separate(q,b,cuts.n,20000,99); q[b,0]-=max(v[0],0)
    return q.ravel(),t,worst
if __name__=='__main__':
    n,hrs=int(sys.argv[1]),float(sys.argv[2]); tag=E('TAG','x%d'%n); end=time.time()+3600*hrs; seed=int(E('SEED','1')); rng=np.random.default_rng(seed); HS=int(E('HS','16384')); dmin=float(E('DMIN','2e-4')); nmax=int(E('NMAX',str(n-1)))
    setup(HS); X=starts(400,n,rng)
    for f in sys.argv[3:]:
        Y=np.load(f)['X'][-500:]; Y=Y[:,:n]; X=np.concatenate([X,Y]) if Y.shape[1]==n else X
    X=X[dm(X)>dmin]; F=feat(X); cc=const(n); cuts=Cuts(nmax); it=0
    while time.time()<end:
        tl=time.time(); q,t,vi=solve(F,cc,cuts,seed=int(rng.integers(1e6)),rounds=int(E('ROUNDS','6')))
        if q is None: break
        tl=time.time()-tl; G=cc+F@q; setup(int(E('S','1024')),rng.uniform(0,1,2)); m=int(E('BATCH','64')); Z=starts(m,n,rng); nb=m//4 if it%2 else 3*m//4; a=np.argsort(G)[:nb]; Z[:nb]=X[a]+rng.normal(0,1,Z[:nb].shape)*np.exp(rng.uniform(np.log(1e-4),np.log(1e-2),(nb,1,1))); Z=Z[dm(Z)>dmin]
        ta=time.time(); Z=anneal(Z,q,int(E('STEPS','2000')),float(rng.choice([.01,.03,.1])) if it%2 else 1e-3,1e-4,float(rng.choice([3.5,5,7])),int(rng.integers(1e6)),dmin); setup(HS); f=feat(Z); v=cc+f@q; X=np.concatenate([X,Z]); F=np.concatenate([F,f]); it+=1; g=cc+F@q
        if len(X)>1600: k=np.argsort(g)[:1100]; X=X[k]; F=F[k]; g=g[k]
        z=Z[v.argmin()]; print('it',it,'lp %.1f'%t,'(%ds, %d cuts, viol %.1e)'%(tl,sum(map(len,cuts.H)),vi),'pool %.1f found %.1f med %.1f'%(G.min(),v.min(),np.median(v)),'diam %.3f dmin %.4f'%(np.linalg.norm(z[:,None]-z,axis=-1).max(),dm(z[None])[0]),'pool',len(X),'(%ds)'%(time.time()-ta),flush=True)
        np.savez('out/%s.npz'%tag,X=X,q=q,t=t,G=g,NL=NL,LOW=LOW,NB=NB)
