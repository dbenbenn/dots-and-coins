"""lp.py N HOURS [THREADS]: is there an averaged inequality with all partners credited that excludes every N-point set?
Direction by direction: M = number of partners whose region reaches the unit circle, N = number that reach level s = |y|^2.
If no copy covers X then M >= 1 always, and (n-1)*2sqrt3 = n*pi + 1/2 sum_k int du int_1 ds [N >= 1]. Replace [N >= 1] by quadratics q_s(M, N)
below it for M >= 1 (levels s < 1: below 0). LP over q against a pool of sets, annealing for new sets. G(X) > 0 for all X would exclude them (units 1e-4)."""
import numpy as np, ctypes, os, sys, json, time
from scipy.optimize import linprog
H=os.path.dirname(os.path.abspath(__file__)); lib=ctypes.CDLL(H+'/q.so'); S3=3**.5; P=lambda a:a.ctypes.data_as(ctypes.c_void_p)
SHIGH=1+np.arange(12)/36+1/72                     # midpoints of 12 levels in [1, 4/3]
SLOW=np.array([.2,.4,.6,.8,.95]); NB=int(os.environ.get('NB','1'))   # NB: bins of the direction in the 30 degree sector
def samples(S,sh=(0.,0.)):
    i=np.arange(S); a=2*np.pi*((i+.5)/S+sh[0]); u=((i*0.6180339887498949+sh[1])%1); return a,(2*u-1)*np.pi/6      # both halves of the sector: with one half only, a set and its mirror image differ
def setup(S,sh=(0.,0.)):
    global LV
    a,u=samples(S,sh); hx=1/np.cos(u)**2; W=[]; T=[]; LV=[]
    W.append(np.zeros(S)); T.append(1.); LV.append(('m',0,0))
    for s in SLOW: W.append(np.full(S,np.pi)); T.append(s**-.5); LV.append(('lo',s,0))   # a free weight; scale irrelevant
    for s in SHIGH:
        for b in range(NB):
            hw=np.clip((hx-(s-1/72))*36,0,1)/36      # length of the level's interval inside the hexagon
            W.append(np.pi*hw*((abs(u)*6/np.pi*NB).astype(int).clip(0,NB-1)==b)); T.append(s**-.5); LV.append(('hi',s,b))
    f=np.float32; W=np.array(W,f); T=np.array(T,f); lib.setup(S,len(T),P(a.astype(f)),P(u.astype(f)),P(T),P(np.ascontiguousarray(W))); return len(T)
def feat(X,full=0):
    X=np.ascontiguousarray(X,float); o=np.zeros((len(X),len(LV)*6)); lib.feat(len(X),X.shape[1],P(X),P(o),full); return o*1e4
def const(n): return (n*np.pi-(n-1)*2*S3)*1e4
def validity(n):
    """rows A q <= b for the coefficient vector"""
    A=[];b=[]; MN=[(M,N) for M in range(1,n) for N in range(M+1)]
    for l,(t,s,_) in enumerate(LV):
        if t=='m': continue
        for M,N in (MN if t=='hi' else [(M,N) for M in range(1,n) for N in range(M,n)]):
            r=np.zeros(len(LV)*6); r[6*l:6*l+6]=[1,M,N,M*M,M*N,N*N]; A.append(r); b.append(1. if t=='hi' and N>=1 else 0.)
    return np.array(A),np.array(b)
def starts(m,n,rng):
    X=np.zeros((m,n,2))
    for i in range(m):
        t=i%6
        if t<3: X[i]=rng.uniform(0,[1.5,3,7][t],(n,2))
        else:
            A=np.array([(2*a+b,S3*b) for a in range(-4,5) for b in range(-4,5)]); A=A[np.argsort(((A-rng.uniform(-1,1,2))**2).sum(1))]
            j=np.arange(n)//[1,2,3][t-3]; an=rng.uniform(0,7); w=rng.uniform(0,.5)*np.array([np.cos(an),np.sin(an)]); X[i]=A[j]+w*(np.arange(n)%[1,2,3][t-3])[:,None]+rng.normal(0,.01,(n,2))
        if i%2:                                   # clumps at a random scale: g groups, spread by s, each of size e; groups sometimes on the lattice of spacing 2
            g=rng.integers(1,n+1); s,e=np.exp(rng.uniform(np.log(1e-3),np.log(3),2)); C=rng.normal(0,1,(g,2))*s
            if rng.random()<.4: C=C*0+np.array([(0,0),(2,0),(1,S3),(-1,S3),(-2,0),(-1,-S3),(1,-S3),(3,S3),(4,0),(0,2*S3),(2,2*S3),(-3,S3),(3,-S3),(0,-2*S3),(5,S3),(-4,0),(5,-S3),(6,0)])[:g]
            if rng.random()<.2: C[:,1]=0
            X[i]=C[rng.integers(0,g,n)]+rng.normal(0,1,(n,2))*min(e,s if g>1 else 3)
    return X-X.mean(1,keepdims=True)
if __name__=='__main__':
    n=int(sys.argv[1]); end=time.time()+3600*float(sys.argv[2]); rng=np.random.default_rng(n); SS=int(os.environ.get('S','1024')); tag=os.environ.get('TAG','%d_%d'%(n,NB))
    setup(65536); X=starts(3000,n,rng)
    g=feat(X[:60],1); lo=None
    for fn in ('../fourteen/scan.jsonl','../fourteen/mix_15.jsonl'):
        Y=[json.loads(l) for l in open(fn)]; Y=[d['X'] for d in Y if len(d['X'])>=n]; 
        if Y: X=np.concatenate([X,np.array([y[:n] for y in Y])])
    A,b=validity(n)
    if len(sys.argv)>3:
        for w in sys.argv[3:]: X=np.concatenate([X,np.load(w)['X']])
    dm=lambda X:(np.linalg.norm(X[:,:,None]-X[:,None],axis=-1)+9*np.eye(X.shape[1])).min((1,2)); X=X[dm(X)>2e-4]      # distinct points only
    F=feat(X); c0=const(n); w0=np.load(sys.argv[3])['q'] if len(sys.argv)>3 and NB==1 else None
    if len(F)>3500: k=np.random.default_rng(1).permutation(len(F))[:3500] if w0 is None else np.argsort(c0+F@w0)[:3500]; X=X[k]; F=F[k]; D=F.shape[1]; it=0
    while time.time()<end:
        # max t: c0 + F q >= t, A q <= b, |q| <= 50
        tl=time.time(); r=linprog(np.r_[np.zeros(D),-1],A_ub=np.vstack([np.hstack([-F,np.ones((len(F),1))]),np.hstack([A,np.zeros((len(A),1))])]),b_ub=np.r_[np.full(len(F),c0),b],bounds=[(-50,50)]*D+[(None,None)],method='highs-ipm' if NB>1 else 'highs')
        tl=time.time()-tl
        if r.status: print('lp',r.message); break
        q=r.x[:D]; t=-r.fun; G=c0+F@q; setup(SS,rng.uniform(0,1,2)); m=120; Z=starts(m,n,rng); nb=24 if it%2 else 90; a=np.argsort(G)[:nb]; Z[:nb]=X[a]+rng.normal(0,1,Z[:nb].shape)*np.exp(rng.uniform(np.log(1e-4),np.log(1e-2),(nb,1,1))); e=np.zeros(m)
        T0=float(rng.choice([.01,.03,.1])) if it%2 else 1e-3; t1=time.time()
        lib.anneal(m,n,P(Z),P(e),P(np.ascontiguousarray(q,np.float32)),ctypes.c_int(int(os.environ.get('STEPS','6000'))),ctypes.c_float(T0),ctypes.c_float(1e-4),ctypes.c_float(float(rng.choice([3.5,5,7]))),ctypes.c_int(int(rng.integers(1e6))))
        Z=Z[dm(Z)>2e-4]; setup(65536); f=feat(Z); v=c0+f@q; X=np.concatenate([X,Z]); F=np.concatenate([F,f]); it+=1
        if len(F)>4500: k=np.argsort(c0+F@q)[:3000]; X=X[k]; F=F[k]      # keep the sets that matter
        print('it %d'%it,'lp s %d'%tl,json.dumps(dict(n=n,lp=round(t,1),found=round(float(v.min()),1),med=round(float(np.median(v)),1),pool=len(X),secs=round(time.time()-t1))),flush=True)
        np.savez('run_%s.npz'%tag,q=q,X=X,F=F,t=t,worst=Z[v.argmin()])
