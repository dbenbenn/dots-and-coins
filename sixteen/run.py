"""run.py CLASS N HOURS [POOL.npz ...]: best averaged inequality with tables phi_l(M,N) of a given class, against an adversarial pool.
CLASS: q (quadratic), c (cubic), k4 (quartic), any (arbitrary, phi(0,0) <= CAP); all with phi <= [N>=1] for 1<=M<=n-1.
MODE (env): 0 one table for all sets; 3 menu, best table per set; 1 best per point; 2 best per point and level (menu grows, LP per set/point/level).
DMIN: least distance allowed. The value printed: lp (upper bound of what the class can do), found (new sets under the current table/menu)."""
from base import *
from gens import mix
from scipy.optimize import linprog
import scipy.sparse as sp
CUBL=int(os.environ.get('CUBL','99')); DEG=[0]*4096    # CUBL: only the first CUBL levels get cubic terms
def basis(cls,n):
    m,k=MM/(n-1.),NN/(n-1.)
    deg={'q':2,'c':3,'k4':4}.get(cls)
    if deg: return np.stack([m**a*k**b for a in range(deg+1) for b in range(deg+1-a)],1)
    if cls[0]=='=':                             # '=1,m,n,mm,mn,nn,mmm': explicit monomials
        return np.stack([m**t.count('m')*k**t.count('n') for t in cls[1:].split(',')],1)
    c=[(0,0)]+[tuple(x) for x in cells(n)]; B=np.zeros((1024,len(c)))
    for i,(M,N) in enumerate(c): B[32*M+N,i]=1
    return B
def valid(B,n,cap):
    c=cells(n); j=c[:,0]*32+c[:,1]; A=B[j]; b=(c[:,1]>0)*1.
    return np.vstack([A,B[:1]]),np.r_[b,cap]
def solve(F,B,A,b,cc):
    """max t: cc + sum_l <F[i,l], B q_l> >= t; q_l valid"""
    G=np.einsum('ilc,cd->ild',F,B); m,l,D=G.shape; G=G.reshape(m,-1); sc=1e3
    U=sp.vstack([sp.hstack([sp.csr_matrix(-G/sc),np.ones((m,1))]),sp.hstack([sp.block_diag([A]*l),sp.csr_matrix((l*len(A),1))])]).tocsr()
    r=linprog(np.r_[np.zeros(l*D),-1],A_ub=U,b_ub=np.r_[np.full(m,cc/sc),np.tile(b,l)],bounds=[((None,None) if (z//D)<CUBL or DEG[z%D]<3 else (0,0)) for z in range(l*D)]+[(None,None)],method='highs-ipm')
    if r.x is None: print('LP fail',r.message); return None,None
    q=r.x[:-1].reshape(l,D); return q@B.T,-r.fun*sc
if __name__=='__main__':
    cls,n,hrs=sys.argv[1],int(sys.argv[2]),float(sys.argv[3]); cap=float(os.environ.get('CAP','1' if cls=='any' else '50')); dmin=float(os.environ.get('DMIN','2e-4')); tag=os.environ.get('TAG',cls+str(n)); end=time.time()+3600*hrs; seed=int(os.environ.get('SEED','1'))
    HS=int(os.environ.get('HS','16384')); rng=np.random.default_rng(seed); setup(HS); B=basis(cls,n); A,b=valid(B,n,cap); cc=const(n)
    if cls=='c': DEG[:]=[a+z for a in range(4) for z in range(4-a)]+[0]*4000
    if cls[0]=='=': DEG[:]=[len(t.replace('1','')) for t in cls[1:].split(',')]+[0]*4000
    SS=int(os.environ.get('S','1024')); steps=int(os.environ.get('STEPS','4000'))
    X=starts(500,n,rng)
    for w in sys.argv[4:]:
        Y=np.load(w)['X'][-600:]; Y=Y[:, :n] if Y.shape[1]>=n else Y; X=np.concatenate([X,Y]) if Y.shape[1]==n else X
    X=X[dm(X)>dmin]; F=hist(X); it=0
    while time.time()<end:
        tl=time.time(); tab,t=solve(F,B,A,b,cc); tl=time.time()-tl
        if tab is None: break
        G=cc+(F*tab).sum((1,2)); setup(SS,rng.uniform(0,1,2)); m=96; Z=starts(m,n,rng) if it%4==0 else mix(m,n,rng,X[np.argsort(G)[:300]]); nb=[72,16,60,16][it%4]; a=np.argsort(G)[:nb]; Z[:nb]=X[a]+rng.normal(0,1,Z[:nb].shape)*np.exp(rng.uniform(np.log(1e-4),np.log(1e-2),(nb,1,1)))
        T0=float(rng.choice([.01,.03,.1])) if it%2 else 1e-3; ta=time.time(); Z=Z[dm(Z)>dmin]
        Z,e=anneal(Z,tab,0,steps,T0,1e-4,float(rng.choice([3.5,5,7,9])),int(rng.integers(1e6)),dmin); setup(HS); f=hist(Z); v=cc+(f*tab).sum((1,2)); X=np.concatenate([X,Z]); F=np.concatenate([F,f]); it+=1
        if len(X)>2600: k=np.argsort(cc+(F*tab).sum((1,2)))[:1800]; X=X[k]; F=F[k]
        w=Z[v.argmin()]; print('it',it,'lp %.1f'%t,'(%ds)'%tl,'found %.1f med %.1f'%(v.min(),np.median(v)),'diam %.3f'%np.linalg.norm(w[:,None]-w,axis=-1).max(),'dmin %.4f'%dm(w[None])[0],'pool',len(X),'(%ds)'%(time.time()-ta),flush=True)
        np.savez('out/%s.npz'%tag,X=X,tab=tab,t=t,G=cc+(F*tab).sum((1,2)))
