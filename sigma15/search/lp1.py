"""lp1.py N HOURS: as lp.py, but every pair average is bounded by one-distance averages: E[1_i 1_j] <= min(E 1_i, E 1_j) where its coefficient is
negative, >= max(0, E 1_i + E 1_j - 1) where positive. Then only functions of one distance need certified tables."""
import lp; from lp import *
l1=ctypes.CDLL(H+'/q1.so'); RES=1024.; RM=15.; n=int(sys.argv[1]); end=time.time()+3600*float(sys.argv[2]); rng=np.random.default_rng(n+100); tag=os.environ.get('TAG','p%d'%n); f4=np.float32
setup(16384); L=len(lp.LV); fn='tab1.npz'
if os.path.exists(fn): T=np.load(fn); E,W=T['E'],T['W']
else:
    r=np.arange(int(RM*RES)+2)/RES; r[0]=1e-5; X=np.zeros((len(r),2,2)); X[:,1,0]=r; E=0
    for q in range(4): setup(16384,rng.uniform(0,1,2)); F=feat(X)/1e4; E=E+F.reshape(len(r),L,6)/8
    W=E[0,:,0].copy(); E=np.hstack([E[:,:,1],E[:,:,2]]); np.savez(fn,E=E,W=W)
l1.setup1(len(E),L,ctypes.c_float(RES),P(np.ascontiguousarray(E,f4)),P(W.astype(f4)))
def feat1(X): X=np.ascontiguousarray(X,float); o=np.zeros((len(X),L*9)); l1.feat1(len(X),X.shape[1],P(X),P(o)); return o*1e4
A6,b=validity(n); A=np.zeros((len(A6),L*9))
for l in range(L):
    A[:,9*l:9*l+6]=A6[:,6*l:6*l+6]; A[:,9*l+6:9*l+9]=A6[:,6*l+3:6*l+6]
bd=([(-50,50)]*3+[(0,50)]*3+[(-50,0)]*3)*L; D=9*L
X=starts(1200,n,rng); 
for q in ('t%d'%n,'%d_1'%n):
    if os.path.exists('run_%s.npz'%q): X=np.concatenate([X,np.load('run_%s.npz'%q)['X'][:1500]])
F=feat1(X); c0=const(n); it=0
while time.time()<end:
    r=linprog(np.r_[np.zeros(D),-1],A_ub=np.vstack([np.hstack([-F,np.ones((len(F),1))]),np.hstack([A,np.zeros((len(A),1))])]),b_ub=np.r_[np.full(len(F),c0),b],bounds=bd+[(None,None)],method='highs')
    if r.status: print('lp',r.message); break
    q=r.x[:D]; t=-r.fun; G=c0+F@q; m=192; Z=starts(m,n,rng); a=np.argsort(G)[:32]; Z[:32]=X[a]+rng.normal(0,.003,Z[:32].shape); e=np.zeros(m); t1=time.time()
    l1.anneal1(m,n,P(Z),P(e),P(np.ascontiguousarray(q,f4)),ctypes.c_int(60000),ctypes.c_float(float(rng.choice([.01,.03,.1]))),ctypes.c_float(1e-4),ctypes.c_float(float(rng.choice([3.5,5,7]))),ctypes.c_int(int(rng.integers(1e6))))
    f=feat1(Z); v=c0+f@q; chk=float(abs(v-n*0-(c0+1e4*(e+n*float((q.reshape(L,9)[:,0]*W).sum())))).max()); X=np.concatenate([X,Z]); F=np.concatenate([F,f]); it+=1
    if len(F)>7000: k=np.argsort(c0+F@q)[:5000]; X=X[k]; F=F[k]
    print('it %d'%it,json.dumps(dict(n=n,lp=round(t,1),found=round(float(v.min()),1),med=round(float(np.median(v)),1),chk=round(chk,1),pool=len(X),secs=round(time.time()-t1))),flush=True)
    np.savez('run_%s.npz'%tag,q=q,X=X,F=F,t=t,worst=Z[v.argmin()])
