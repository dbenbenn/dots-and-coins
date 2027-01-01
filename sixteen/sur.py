"""sur.py TABLE SECONDS POOL...: a triangle inequality from the cubic one. T3(x1,x2,x3) >= u(x1,x2)+u(x1,x3)+u(x2,x3) AFTER averaging over rotations (not ray by ray);
G_u(X) = (cubic bound without its three-partner part) + 13 sum_k sum_{pairs of partners} u. LP over u: max of the least G_u over the pool, cuts from climbing on T3 - sum u, new sets from the pools."""
from base import *
import run, scipy.sparse as sp
from scipy.optimize import linprog
LT=ctypes.CDLL(H+'/t3.so'); fl=np.float32; n=16
d=np.load(sys.argv[1]); T=d['tab']; secs=float(sys.argv[2]); B=run.basis('c',n); co=np.linalg.lstsq(B,T.T,rcond=None)[0].T; ex=[(a,b) for a in range(4) for b in range(4-a)]; c={e:co[:,i]/15**3 for i,e in enumerate(ex)}
C2=lambda x:x*(x-1)/2; C3=lambda x:x*(x-1)*(x-2)/6
TRI=np.stack([6*c[3,0][l]*C3(MM)+2*c[2,1][l]*NN*C2(MM-1)*(MM>=1)+2*c[1,2][l]*C2(NN)*(MM-2)+6*c[0,3][l]*C3(NN) for l in range(NL)])
def t3setup(S,sh=(0.,0.)):
    i=np.arange(S); a=2*np.pi*((i+.5)/S+sh[0]); v=(2*((i*0.6180339887498949+sh[1])%1)-1)*np.pi/6; hx=1/np.cos(v)**2; cap=(SH[None]<hx[:,None]).sum(1).astype(np.int32); D=NL+2; w=np.pi/(3*NL)*1e4; q=np.zeros((NL+1,D,D,D))
    a1,a2,a3=np.meshgrid(*[np.arange(D)]*3,indexing='ij'); Cc=[(x>=1)*1. for x in (a1,a2,a3)]
    for l in range(NL):
        A=[(x>=l+2)*1. for x in (a1,a2,a3)]; f=6*c[3,0][l]*Cc[0]*Cc[1]*Cc[2]+2*c[2,1][l]*(Cc[0]*Cc[1]*A[2]+Cc[0]*A[1]*Cc[2]+A[0]*Cc[1]*Cc[2])+2*c[1,2][l]*(Cc[0]*A[1]*A[2]+A[0]*Cc[1]*A[2]+A[0]*A[1]*Cc[2])+6*c[0,3][l]*A[0]*A[1]*A[2]; q[l+1:]+=w*f
    LT.setup(S,NL,P(a.astype(fl)),P(v.astype(fl)),P(np.r_[1,SH**-.5].astype(fl)),P(cap),P(np.ascontiguousarray(q,fl)))
RN=np.array([0,.005,.02,.05,.1,.2,.35,.6,1,1.45,1.8,2,2.2,2.6,3.1,3.46,3.8,4.2,5,6,8,12.]); GRID=os.environ.get('GRID','a')
if GRID=='a': RN=np.array([0,.03,.1,.25,.5,1,1.6,2,2.5,3.46,5,12.])
if GRID=='m': RN=np.array([0,.01,.03,.08,.2,.4,.7,1.1,1.46,1.8,2,2.3,2.8,3.46,4.2,6,12.])
TH=np.pi*np.array([0,1/6,1/3,1/2,2/3,1]) if GRID=='a' else np.pi*np.array([0,1/18,1/6,1/3,1/2,2/3,1]) if GRID=='m' else np.pi*np.array([0,1/36,1/12,1/6,1/4,1/3,5/12,1/2,2/3,5/6,1]); NR,NT=len(RN),len(TH); NU=NR*(NR+1)//2*NT; LT.nodes(NR,P(RN.astype(fl)),NT,P(TH.astype(fl)))
def hats(Q): Q=np.ascontiguousarray(Q,float); m=len(Q); ix=np.zeros((m,8),np.int32); w=np.zeros((m,8)); LT.hats(m,P(Q),P(ix),P(w)); return ix,w
def rows3(X): m=len(X); X=X.reshape(m,3,2); Q=np.concatenate([np.concatenate([X[:,a],X[:,b]],1) for a,b in ((0,1),(0,2),(1,2))]); ix,w=hats(Q); r=np.tile(np.arange(m),3).repeat(8); return sp.csr_matrix((w.ravel(),(r,ix.ravel())),(m,NU))
JJ=np.array([(k,i,j) for k in range(n) for i in range(n) for j in range(i) if k not in (i,j)])
def rowsX(X):
    m=len(X); Q=np.concatenate([X[:,JJ[:,1]]-X[:,JJ[:,0]],X[:,JJ[:,2]]-X[:,JJ[:,0]]],2).reshape(-1,4); ix,w=hats(Q); return sp.csr_matrix((13*w.ravel(),(np.arange(m).repeat(8*len(JJ)),ix.ravel())),(m,NU))
def T3(X): X=np.ascontiguousarray(X.reshape(-1,6),float); o=np.zeros(len(X)); LT.t3(len(X),P(X),P(o)); return o
def climb(X,u,steps,seed): X=np.ascontiguousarray(X.reshape(-1,6),float).copy(); o=np.zeros(len(X)); LT.climb(len(X),P(X),P(o),P(u.astype(fl)),steps,seed,CF(14.)); return X,o
def triples(m,rng,X):
    a=m//2; r=np.exp(rng.uniform(np.log(1e-3),np.log(12),(a,3))); r=np.where(rng.random((a,3))<.4,rng.uniform(0,6,(a,3)),r); t=rng.uniform(0,2*np.pi,(a,3)); A=np.stack([r*np.cos(t),r*np.sin(t)],2).reshape(a,6)
    i=rng.integers(0,len(X),m-a); q=np.array([rng.permutation(n)[:4] for _ in i]); B_=np.concatenate([X[i,q[:,z]]-X[i,q[:,0]] for z in (1,2,3)],1); return np.r_[A,B_]
if __name__=='__main__':
    rng=np.random.default_rng(1); t0=time.time(); X=np.concatenate([np.load(f)['X'][:int(os.environ.get('PER','250'))] for f in sys.argv[3:] if np.load(f)['X'].shape[1]==n]); setup(32768); h=hist(X); G=const(n)+(h*T).sum((1,2)); G2=G-(h*TRI).sum((1,2)); t3setup(8192)
    x=X[0]; tr=[(k,a,b,e) for k in range(n) for a in range(n) for b in range(a) for e in range(b) if k not in (a,b,e)]; tr=np.array(tr); s=T3(np.concatenate([x[tr[:,z]]-x[tr[:,0]] for z in (1,2,3)],1)).sum(); print('check of the split: sum of T3 %.0f, from counts %.0f'%(s,(h[0]*TRI).sum())); print('sets',len(X),'cubic min %.0f; three-partner part of the sets: from %.0f to %.0f'%(G.min(),(G2-G).min(),(G2-G).max()),flush=True)
    R=rowsX(X); Y=triples(int(os.environ.get('Y0','6000')),rng,X); v3=T3(Y); A=rows3(Y); it=0
    while time.time()-t0<secs:
        U=sp.vstack([sp.hstack([-R/1e3,np.ones((len(X),1))]),sp.hstack([A,sp.csr_matrix((A.shape[0],1))])]).tocsr(); tl=time.time()
        r=linprog(np.r_[np.zeros(NU),-1],A_ub=U,b_ub=np.r_[G2/1e3,v3],bounds=[(-60,60)]*NU+[(None,None)],method='highs-ipm',options=dict(time_limit=60.)); 
        if r.x is None: print(r.message); break
        u=r.x[:NU]; tl=time.time()-tl; Z,o=climb(np.r_[triples(3000,rng,X),Y[rng.integers(0,len(Y),1000)]],u,60,it); bad=o<-1e-3; it+=1; print('it',it,'G_u on the pool %.0f'%(-r.fun*1e3),'(%ds)'%tl,'violated %d of %d, worst %.2f, mean %.3f'%(bad.sum(),len(Z),o.min(),np.minimum(o,0).mean()),flush=True)
        Y=np.r_[Y,Z[bad]]; v3=np.r_[v3,T3(Z[bad])]; A=rows3(Y)
        if len(Y)>int(os.environ.get('YM','14000')): sl=v3-A@u; k=np.argsort(sl)[:int(os.environ.get('YM','14000'))*2//3]; Y=Y[k]; v3=v3[k]; A=rows3(Y)
        np.savez('out/%s.npz'%os.environ.get('TAG','sur'),u=u,RN=RN,TH=TH,t=-r.fun*1e3,X=X)
