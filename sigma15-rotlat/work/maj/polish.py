"""polish.py: search for violations H - P anywhere (all z of the cells) and removal by extra dual variables at the points found"""
from tilt import *; import ctypes; LG=ctypes.CDLL(os.path.dirname(os.path.abspath(__file__))+'/libgs.so')
def lat(rg,n):
    i=rg.integers(-1,3,n); j=rg.integers(-1,2,n); return np.stack([2.*i+j,S3*j],1)
def cand(rg,n,nd):
    """points: a third uniform, the rest near x, x - w or w in the lattice (distances 3e-4 to .1, log uniform)"""
    k=rg.integers(0,len(nd)-1,n); t=np.where(rg.random(n)<.5,rg.integers(0,2,n),rg.random(n)); nd=np.asarray(nd); z=nd[k]*(1-t)+nd[k+1]*t; psi=rg.random(n)*np.pi/6; x=np.stack([2*rg.random(n)+rg.random(n),S3*rg.random(n)],1); u=rg.random(n); d_=10**rg.uniform(-3.5,-1,n); al=2*np.pi*rg.random(n); e=np.stack([d_*np.cos(al),d_*np.sin(al)],1); L=lat(rg,n); w=np.stack([z*np.cos(psi),z*np.sin(psi)],1); m1=(u>.4)&(u<.7); m2=u>=.7
    x[m1]=(L+e)[m1]; x[m2]=(L+e+w)[m2]; c=(rg.random(n)<.2); psi[c]=np.minimum(d_[c]*rg.random(c.sum())*3,np.pi/6)
    c=(rg.random(n)<.12)&((abs(nd[k]-2)<1e-6)|(abs(nd[k+1]-2)<1e-6)); s_=10**rg.uniform(-3,0,n); t[c]=np.where(abs(nd[k]-2)<1e-6,s_,1-s_)[c]; psi[c]=10**rg.uniform(-4,-1.5,c.sum()); return np.c_[x,psi,k,t]
def zof(nd,p): nd=np.asarray(nd); k=p[:,3].astype(int); return nd[k]*(1-p[:,4])+nd[k+1]*p[:,4]
def Pat(f,a,p):
    v=np.zeros(len(p)); k=p[:,3].astype(int)
    for q in np.unique(k):
        s=np.flatnonzero(k==q); c0,c1=f.full(a[q]),f.full(a[q+1])
        for b in np.array_split(s,max(1,len(s)//1000)):
            X=np.exp(2j*np.pi*(p[b,:2]@f.q.T)).astype(C64); E=np.exp(1j*np.outer(p[b,2],f.m)).astype(C64); t=p[b,4]; v[b]=(1-t)*np.einsum('iq,iq->i',X,E@c0.T).real+t*np.einsum('iq,iq->i',X,E@c1.T).real
    return v
def dlat(u):
    b=np.round(u[:,1]/S3)[:,None]+np.arange(-1,2); r=[]
    for c in b.T: X=u[:,0]-c; X=X-2*np.round(X/2); r.append(np.hypot(X,u[:,1]-S3*c))   # rows c: lattice points (c mod 2 + 2i, S3 c)
    return np.min(r,0)
def near(q):
    w=np.stack([q[:,3]*np.cos(q[:,2]),q[:,3]*np.sin(q[:,2])],1); return np.minimum(np.minimum(dlat(q[:,:2]),dlat(q[:,:2]-w)),dlat(w))
def Hs(q,single,low=None):
    """H at points; within 1e-3 of a lattice point, where hcell can be too large, the value of the sampling program (only where it could matter: hcell above low)"""
    h=Hpt(q,single); i=np.flatnonzero((near(q)<1e-3)&(True if low is None else h>low))
    if len(i): h[i]=np.minimum(h[i],hp(q[i],23040)[:,1 if single else 0]+.003)
    return h
def gap(f,K,nd,a,p): P_=Pat(f,a,p); return Hs(np.c_[p[:,:3],zof(nd,p)],K=='E',P_+.01)-P_
def search(f,K,nd,a,rg,n=20000,keep=300,steps=14,sep=.02,extra=None,cell=None):
    """local maxima of H - P: the best of n candidates, improved by random moves"""
    p=cand(rg,n,nd)
    if cell is not None: q=cand(rg,n,nd[cell:cell+2]); q[:,3]=cell; p=q
    g=gap(f,K,nd,a,p)
    if extra is not None and len(extra): p=np.r_[p,extra]; g=np.r_[g,gap(f,K,nd,a,extra)]
    st=g.copy(); i=np.argsort(-g)[:keep]; p,g=p[i],g[i]; h=.02
    for s in range(steps):
        q=np.repeat(p,4,0); m=len(q); sc=h*10**rg.uniform(-1.5,0,m); q[:,:3]+=rg.normal(size=(m,3))*sc[:,None]; j=rg.random(m)<.3; q[j,4]=np.clip(q[j,4]+rg.normal(size=j.sum())*.3,0,1); q[j&(rg.random(m)<.4),4]=rg.integers(0,2); G=gap(f,K,nd,a,q).reshape(-1,4); b=G.argmax(1); r=np.arange(len(p)); u=G[r,b]>g; p[u]=q.reshape(-1,4,5)[r,b][u]; g[u]=G[r,b][u]; h*=.8
    o=np.argsort(-g); P_,g_=[],[]
    for i in o:
        if all((p[i,3]!=y[3]) or abs(p[i,4]-y[4])>.4 or np.abs(p[i,:3]-y[:3]).max()>sep for y in P_): P_.append(p[i]); g_.append(g[i])
    return np.array(P_),np.array(g_),st
SL=float(os.environ.get('SL','0'))   # slack: targets H - SL (repair of a window where P >= H is out of reach, e.g. the cliff of H in J1b)
class Pool:
    """constraints at single points with their Gram matrix"""
    def __init__(s,f,K,nd,mk=None): s.f,s.K,s.nd,s.mk=f,K,nd,mk or [np.ones((len(f.reps),f.M+1),np.float32)]*len(nd); s.p=np.zeros((0,5)); s.e=np.zeros(0); s.h=np.zeros(0); s.F=np.zeros((0,len(f.reps)*(f.M+1)),C64); s.G=np.zeros((0,0)); s.wt=(f.wt[:,None]*np.where(f.m>0,.5,1.)*f.nrm).ravel().astype(np.float32)
    def feat(s,p):
        f=s.f; o=np.zeros((len(p),len(f.reps),f.M+1),C64); fac=(np.where(f.m>0,2,1)/(12.*f.nrm)).astype(np.float32); X=np.exp(-2j*np.pi*(p[:,:2]@f.q.T)).astype(C64); E=(np.exp(-1j*np.outer(p[:,2],f.m))*fac).astype(C64)
        for g in range(12): t=X[:,f.G[g]][:,:,None]*np.conj(f.ph[f.G[g]])[None]*E[:,None]; o+=t if g<6 else np.conj(t)
        z=o[:,f.r0].copy(); o[:,f.r0]=np.where(f.m%6==0,z.real,0); return o.reshape(len(p),-1)
    def gram(s,p,A,q,B):
        r=np.zeros((len(p),len(q))); ks=np.unique(p[:,3]).astype(int); ks=np.unique(np.r_[ks,ks+1]); w=lambda p,k: (p[:,3]==k)*(1-p[:,4])+(p[:,3]==k-1)*p[:,4]; done={}
        for k in ks:
            u,v=w(p,k),w(q,k); i,j=np.flatnonzero(u),np.flatnonzero(v)
            if len(i) and len(j): m=s.wt*s.mk[k].ravel(); X,Y=A[i],B[j]; r[np.ix_(i,j)]+=u[i][:,None]*v[j][None]*((X.real*m)@Y.real.T+(X.imag*m)@Y.imag.T)
        return r
    def add(s,p,h=None):
        if not len(p): return
        F1=np.concatenate([s.feat(b) for b in np.array_split(p,max(1,len(p)//50))])
        P_=np.r_[s.p,p]; F2=np.r_[s.F,F1]; n=len(s.p); G=np.zeros((len(P_),)*2); G[:n,:n]=s.G; C_=s.gram(p,F1,P_,F2); G[n:]=C_; G[:,n:]=C_.T; s.p,s.F,s.G=P_,F2,G; s.e=np.r_[s.e,np.zeros(len(p))]; s.h=np.r_[s.h,Hs(np.c_[p[:,:3],zof(s.nd,p)],s.K=='E') if h is None else h]
        k=np.diag(s.G)>1e-9   # points that no free node can move (frozen nodes) would break Gauss-Seidel: drop them
        if not k.all(): s.p,s.e,s.h,s.F=s.p[k],s.e[k],s.h[k],s.F[k]; s.G=s.G[np.ix_(k,k)]
    def push(s,a,de):
        k=s.p[:,3].astype(int); t=s.p[:,4]; sh=a[0].shape
        for q in np.unique(k[de!=0]):
            i=np.flatnonzero((k==q)&(de!=0)); a[q]+=((de[i]*(1-t[i])).astype(np.float32)@s.F[i]).reshape(sh)*s.mk[q]; a[q+1]+=((de[i]*t[i]).astype(np.float32)@s.F[i]).reshape(sh)*s.mk[q+1]
    def val(s,a):
        v=np.zeros(len(s.p)); k=s.p[:,3].astype(int); t=s.p[:,4]; A=[(x.reshape(-1).real*s.wt,x.reshape(-1).imag*s.wt) for x in a]
        for q in np.unique(k): i=k==q; B=s.F[i]; v[i]=(1-t[i])*(B.real@A[q][0]+B.imag@A[q][1])+t[i]*(B.real@A[q+1][0]+B.imag@A[q+1][1])
        return v
    def step(s,a,sw=15):
        """all multipliers of the pool, given the rest: Gauss-Seidel"""
        if not len(s.p): return
        D=np.ascontiguousarray(s.h-SL-s.val(a)); e=np.ascontiguousarray(s.e.copy()); G=np.ascontiguousarray(s.G); LG.gs(len(e),sw,ptr(G),ptr(D),ptr(e))
        s.push(a,e-s.e); s.e=e
    def prune(s): k=s.e>0; s.p,s.e,s.h,s.F=s.p[k],s.e[k],s.h[k],s.F[k]; s.G=s.G[np.ix_(k,k)]
def seeds(nd,K,np_=16,na_=24):
    """next to x = lattice point and x = w + lattice point: the direction with the largest H, for angles psi in the twelfth"""
    o=[]; al=(np.arange(na_)+.5)*2*np.pi/na_
    for k in range(len(nd)-1):
        for t in ((0.,.5) if k<len(nd)-2 else (0.,.5,1.)):
            z=nd[k]*(1-t)+nd[k+1]*t
            for sh in ((0,1) if K=='J' else (0,1)):
                for rh in (5e-4,4e-3):
                    ps,A=np.meshgrid((np.arange(np_)+.5)*np.pi/6/np_,al,indexing='ij'); q=np.stack([rh*np.cos(A)+sh*z*np.cos(ps),rh*np.sin(A)+sh*z*np.sin(ps),ps,0*ps+z],-1); h=Hpt(q.reshape(-1,4),K=='E').reshape(np_,na_); i=h.argmax(1); r=np.arange(np_); o.append(np.c_[q[r,i,:3],np.full(np_,k),np.full(np_,t)])
    return np.concatenate(o)
class Pools:
    """one pool for each group of GR cells; coupled only through the coefficients"""
    GR=4
    def __init__(s,f,K,nd,mk): s.L=[Pool(f,K,nd,mk) for _ in range(0,len(nd)-1,s.GR)]
    def add(s,p,h=None): [q.add(p[(p[:,3]//s.GR).astype(int)==i],None if h is None else h[(p[:,3]//s.GR).astype(int)==i]) for i,q in enumerate(s.L)]
    def step(s,a): [q.step(a) for q in s.L]
    def prune(s): [q.prune() for q in s.L]
    def push(s,a): [q.push(a,q.e) for q in s.L if q.e.any()]
    def __len__(s): return sum(len(q.p) for q in s.L)
def searchall(f,K,nd,a,rg,n,keep,extra,ef):
    """search cell by cell"""
    r=[search(f,K,nd,a,rg,n=int(n*ef[k]),keep=int(keep*ef[k]**.7),extra=extra[extra[:,3]==k],cell=k) for k in range(len(nd)-1)]; return np.concatenate([x[0] for x in r]),np.concatenate([x[1] for x in r]),np.concatenate([x[2] for x in r])
def polish(f,K,run,S,w,E,rounds=6,sw=10,sh=3.,seed=0,n=15000,keep=250,log=print,save=None,tau=.05,gam=.1,wr=.6,mk=None,ef=None,gm=None,a0=None,p0=None,dv=False,fixed=None):
    gm=np.array(gm or [.005]*(len(run))); nd,md=zz(run); unit=np.zeros((len(f.reps),f.M+1),C64); unit[f.r0,0]=1; bl=[(z,[(k,1.)]) for k,z in enumerate(nd)]+[(z,[(k,.5),(k+1,.5)]) for k,z in enumerate(md)]; H={z:get(f,K,z) for z,_ in bl}; fx={u:f.slices(XS[u][0]) for u in XS}; HX={(j,XS[u][1][o],u):h for j,(z,_) in enumerate(bl) for u in tags(z,K) for h_ in [getx(f,K,z,u)] for o,h in enumerate(h_)}; rg=np.random.default_rng(seed); of=[np.array(o)+[.013,.029] for o in OF]
    mk=mk or [np.ones((len(f.reps),f.M+1),np.float32)]*len(nd); ef=ef or [1.]*(len(nd)-1)
    a=[]; mean=[]; bases=[S.base(z) for z in nd]; al=allowed(run)
    for k,z in enumerate(nd): x=sum(f.adj(np.asarray(H[z][o]),of[o]) for o in range(4))/4; mean.append(float(x[f.r0,0].real)); a.append(a0[k] if a0 is not None else (x-np.float32(sh)*rho(S,w[k]))*mk[k])
    for y,h in HX.items(): E.setdefault(y,np.zeros(h.shape,np.float32))
    for j,(z,_) in enumerate(bl):
        for o in range(4): E.setdefault((j,o),np.zeros(H[z][0].shape,np.float32))
    for (j,o,*u),e in E.items():
        if e.any(): g=(fx[u[0]] if u else f).adj(e,of[o]); [a[k].__iadd__(np.float32(v)*g*mk[k]) for k,v in bl[j][1]]
    pool=Pools(f,K,nd,mk); pool.add(seeds(nd,K) if p0 is None else p0)
    if fixed is not None: pool.add(fixed[0],fixed[1])
    t0=time.time(); pool.step(a); last=np.zeros((0,5))
    for R in range(rounds+1):
        p,g,st=searchall(f,K,nd,a,rg,n,keep,last,ef)
        if dv:
            from verify import verify
            pv,gv=verify(f,K,nd,a,rg,log=None); p=np.r_[p,pv[:,:5]]; g=np.r_[g,pv[:,5]]; from singular import seeds2; ps_,gs_=seeds2(f,K,nd,a,npsi=30,nd_=36); p=np.r_[p,ps_]; g=np.r_[g,gs_]; log and log('  dense search: max per cell %s; singular seeds %d, max %.2f'%(gv.round(2),len(gs_),gs_.max() if len(gs_) else 0),flush=True)
        T=[S.pair(x)+b for x,b in zip(a,bases)]; left=np.array([t-x.max() for t,x in zip(al,T)])
        if log: log(' polish %d: points: H - P max %.3f, share > .02 %.4f > .1 %.5f; after the search max %.3f, %d maxima > .05, %d > .1; pool %d; left min %.3f %s  %.0fs'%(R,st.max(),(st>.02).mean(),(st>.1).mean(),g.max(),(g>.05).sum(),(g>.1).sum(),len(pool),left.min(),left[::max(1,len(nd)//5)].round(3),time.time()-t0),flush=True)
        if save: np.savez(save,a=np.stack(a),z=nd,mean=mean,left=left,allowed=al,p=p,g=g,Q=np.array([24 if x[f.N[f.reps]>12*256].any() else 16 for x in mk]),M=np.array([60 if x[:,49:].any() else 48 for x in mk]))
        if R==rounds: break
        if R<wr*rounds and a0 is None:
            for k in range(len(nd)): m=T[k].max(); q=np.exp((T[k]-m)/tau); q/=q.sum(); nw=(1-gam)*w[k]+gam*q; a[k]=a[k]-np.float32(sh)*(rho(S,nw)-rho(S,w[k]))*mk[k]; w[k]=nw
        gk=gm[p[:,3].astype(int)]; pool.add(p[g>gk]); last=p[g>np.maximum(gk,.03)]
        for it in range(sw):
            ks=[(j,o,0) for j in range(len(bl)) for o in range(4)]+list(HX); rg.shuffle(ks)
            for j,o,u in ks:
                j,o,u=int(j),int(o),(u if u in XS else 0); z,v=bl[j]; F_,h,ky,ov=(fx[u],HX[j,o,u],(j,o,u),1.) if u else (f,H[z][o],(j,o),1.7); D=np.asarray(h)-np.float32(SL)-F_.ev(sum(np.float32(y)*a[k] for k,y in v),of[o]); e=np.maximum(E[ky]+np.float32(ov/sum(y*y for _,y in v))*D,0); g=F_.adj(e-E[ky],of[o]); E[ky]=e
                for k,y in v: a[k]+=np.float32(y)*g*mk[k]
            if it%2 or it==sw-1: pool.step(a)
        pool.prune()
        if fixed is not None and not any(len(q.p) and (abs(q.p-fixed[0][0]).max(1)<1e-15).any() for q in pool.L): pool.add(fixed[0],fixed[1])
    return nd,a,np.array(mean),E,pool,w
if __name__=='__main__':
    if sys.argv[1]=='test':
        f=Fr(n=N,na=NA); rg=np.random.default_rng(0); nd=[2.,2.001,2.002]; p=cand(rg,40,nd); b=Pool(f,'J',nd); b.add(p); a=[np.zeros((len(f.reps),f.M+1),C64) for _ in nd]; e=rg.normal(size=40); b.push(a,e); print(abs(Pat(f,a,p)-b.G@e).max(),abs(b.val(a)-b.G@e).max(),abs(e@b.G).max(),'self response',np.diag(b.G).round(2)); sys.exit()
    K,z0,z1,out,rd,sw,big=sys.argv[1],float(sys.argv[2]),float(sys.argv[3]),sys.argv[4],int(sys.argv[5]),int(sys.argv[6]),float(sys.argv[7])
    f=Fr(n=N,na=NA); run=runs(K,z0,z1)[0]; S=Sup(f,K); nd,a,mean,E,w,left=tsolve(f,K,run,S,4,12,3.,.05,.3); F_,L_=f.mask(24,60),f.mask(16,48); mk=[L_ if l>big else F_ for l in left]; print('fewer waves at',sum(l>big for l in left),'of',len(left),'nodes'); nd,a,mean,E,w,left=tsolve(f,K,run,S,5,12,3.,.05,.3,E=E,w=w,mk=mk,seed=4)
    ef=[6. if min(left[k],left[k+1])<.85 else 2. if min(left[k],left[k+1])<1.3 else 1. for k in range(len(run))]; polish(f,K,run,S,w,E,rounds=rd,sw=sw,save=out,mk=mk,ef=ef,gm=[.005 if min(left[k],left[k+1])<.95 else .03 if min(left[k],left[k+1])<1.3 else .1 for k in range(len(run))])
