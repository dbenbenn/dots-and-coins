"""solve.py K z0 z1 sweeps out.npz [warm.npz]: majorants at the nodes of the cells of allow.json in [z0, z1] (one run), P >= H - (small violation) at the nodes and, interpolated, in the middle of the cells.
Dual ascent over blocks (z, shifted grid): minimizes |P - (H - shift)|^2 / 2; a large shift means: the least mean value."""
from hgrid import *
def J0a(x): return np.sqrt(2/np.pi/x)*(np.cos(x-np.pi/4)*(1-9/128/x**2)+np.sin(x-np.pi/4)*(1/8/x-75/1024/x**3))
class Ser:
    """series of one far partner (part B)"""
    def __init__(s,RM=120):
        from scipy.special import jv
        f=open(os.path.dirname(os.path.abspath(__file__))+'/../data/one-series.txt'); h=f.readline().split(); A=np.array([list(map(int,f.readline().split())) for _ in range(int(h[2]))]); s.c0=int(h[1])/2**32; k=2*np.pi*np.sqrt(A[:,0]/12); s.r=np.arange(55.7,RM+3.,.0005); s.S=s.c0+np.concatenate([J0a(np.outer(b,k))@(A[:,1]/2**32) for b in np.array_split(s.r,400)])
    def __call__(s,r): return np.interp(r,s.r,s.S)
    def loc(s,h):
        """largest value within h"""
        from scipy.ndimage import maximum_filter1d as mf; o=object.__new__(Ser); o.r=s.r; o.S=mf(s.S,2*int(np.ceil(h/.0005))+1); return o
class Sup:
    """sup over r in [56, RM], phi of S(r) + S(r') + P (J) or S(r) + P (E)"""
    def __init__(s,f,K,RM=90,dr=.005,np_=721):
        from scipy.special import jv
        s.f,s.K,s.S0=f,K,Ser(RM+1); s.S=s.S0.loc(dr/2); s.r=np.arange(56,RM,dr); s.ph=np.linspace(0,np.pi,np_); s.sh=np.unique(f.N[f.N>0]); s.k=2*np.pi*np.sqrt(s.sh/12); X=np.outer(s.r,s.k); B=np.zeros((f.M+1,)+X.shape,np.float32); a,b=jv(0,X),jv(1,X)
        for m in range(f.M+1): B[m]=a; a,b=b,2*(m+1)/X*b-a
        s.B=B; s.co=np.cos(np.outer(s.f.m,s.ph)).astype(np.float32)
    def fine(s,a,z,top=60):
        """accurate sup: around the best places of the grid steps .0005 in r and .05 degree in phi"""
        from scipy.special import jv
        T=s.pair(a)+s.base(z); C_=[]; T=T.copy(); sh,A=s.f.shells(a); k=2*np.pi*np.sqrt(sh/12); best=(-99,0,0)
        for _ in range(top):
            i,j=np.unravel_index(T.argmax(),T.shape); r=np.maximum(s.r[i]+np.arange(-12,13)*.0005,56); ph=np.clip(s.ph[j]+np.arange(-12,13)*np.pi/3600,0,np.pi); X=np.outer(r,k); u,v=jv(0,X),jv(1,X); G=np.zeros((len(r),s.f.M+1))
            for m in range(s.f.M+1): G[:,m]=u@A[m]; u,v=v,2*(m+1)/X*v-u
            V=G@np.cos(np.outer(s.f.m,ph))+a[s.f.r0,0].real+s.S0(r)[:,None]
            if s.K=='J': r2=np.sqrt(r[:,None]**2+z*z-2*r[:,None]*z*np.cos(ph)); V=V+s.S0(r2); V[r2<r[:,None]-1e-9]=-99
            x,y=np.unravel_index(V.argmax(),V.shape); best=max(best,(V[x,y],r[x],ph[y])); T[max(i-2,0):i+3,max(j-2,0):j+3]=-99
        return best
    def base(s,z):
        b=np.repeat(s.S(s.r)[:,None],len(s.ph),1)
        if s.K=='J': r2=np.sqrt(np.maximum(s.r[:,None]**2+z*z-2*s.r[:,None]*z*np.cos(s.ph),0)); b=b+s.S(r2); b[r2<s.r[:,None]]=-99
        return b
    def pair(s,a): sh,A=s.f.shells(a); return np.stack([s.B[m]@A[m].astype(np.float32) for m in range(s.f.M+1)],1)@s.co+a[s.f.r0,0].real
    def __call__(s,a,z,full=0):
        T=s.pair(a)+s.base(z); i=np.unravel_index(T.argmax(),T.shape); return (T if full else T[i]),s.r[i[0]],s.ph[i[1]]
def solve(f,K,run,sweeps,sh=3.,over=1.7,tilt=None,E=None,seed=0,log=print,nof=len(OF),stop=None,mk=None):
    nd,md=zz(run); n=len(nd); bl=[(z,[(k,1.)]) for k,z in enumerate(nd)]+[(z,[(k,.5),(k+1,.5)]) for k,z in enumerate(md)]; H={z:get(f,K,z) for z,_ in bl}; T=[]; mean=[]
    for z in nd: a=sum(f.adj(np.asarray(H[z][o]),np.array(OF[o])+[.013,.029]) for o in range(4))/4; mean.append(float(a[f.r0,0].real)); a=a.copy(); a[f.r0,0]-=sh; T.append(a)
    if mk is None: mk=[np.float32(1)]*n
    if tilt is not None:
        for k in range(n): T[k]=T[k]-tilt[k]
    if E is None: E={(j,o):np.zeros(H[z][0].shape,np.float32) for j,(z,_) in enumerate(bl) for o in range(4)}
    a=[t*m_ for t,m_ in zip(T,mk)]
    for (j,o),e in E.items():
        if e.any(): g=f.adj(e,np.array(OF[o])+[.013,.029]); [a[k].__iadd__(np.float32(w)*g*mk[k]) for k,w in bl[j][1]]
    rg=np.random.default_rng(seed); t=time.time()
    for it in range(sweeps):
        mx=[];vm=[]
        ks=[(j,o) for j in range(len(bl)) for o in range(nof)]; rg.shuffle(ks)
        for j,o in ks:
            z,w=bl[j]; of=np.array(OF[o])+[.013,.029]; D=np.asarray(H[z][o])-f.ev(sum(np.float32(v)*a[k] for k,v in w),of); mx.append(D.max()); vm.append(np.maximum(D,0).mean()); e=np.maximum(E[j,o]+np.float32(over/sum(v*v for _,v in w))*D,0); g=f.adj(e-E[j,o],of); E[j,o]=e
            for k,v in w: a[k]+=np.float32(v)*g*mk[k]
        if log and (it%20==19 or it==sweeps-1): log('  sweep %d: loss of the mean %s, violation max %.3f mean %.5f  %.0fs'%(it+1,np.round([float(x[f.r0,0].real)-m for x,m in zip(a,mean)][::max(1,n//6)],3),max(mx),np.mean(vm),time.time()-t),flush=True)
        if stop and max(mx)<stop: break
    return nd,a,np.array(mean),E
def allowed(run): c=[x[2] for x in run]; return [min(c[max(k-1,0):k+1]) for k in range(len(c)+1)]
if __name__=='__main__':
    K,z0,z1,sw=sys.argv[1],float(sys.argv[2]),float(sys.argv[3]),int(sys.argv[4]); f=Fr(n=N,na=NA); run=runs(K,z0,z1)[0]; nd,a,mean,E=solve(f,K,run,sw); S=Sup(f,K); al=allowed(run)
    for z,x,m,t in zip(nd,a,mean,al): s,r,p=S.fine(x,z); print('%s z %.6f loss %.3f sup %.3f at %.2f %.3f allowed %.3f left %.3f'%(K,z,x[f.r0,0].real-m,s,r,p,t,t-s),flush=True)
    np.savez(sys.argv[5],a=np.stack(a),z=nd,mean=mean,Q=f.Q,M=f.M)
