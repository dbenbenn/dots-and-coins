"""rule.py CLASS N HOURS POOL...: rotation weight centered at the phase of an explicit pair sum Z(X) = sum_{i<j} g(r_ij) e^{6 i phi_ij}.
Value of a set: max over the weights {1, 1 + cos, Fejer 3} centered at arg Z. g is refitted to the first mode of G, the table by LP. Orientation: at rotation alpha the point set is turned by alpha."""
from base import *
import run
from gens import mix
from rotlp import solveB
cls,n,hrs=sys.argv[1],int(sys.argv[2]),float(sys.argv[3]); fl=np.float32; NH=int(os.environ.get('NH','3')); NC=1+2*NH; fj=lambda K:[2*max(0,1-m/(K+1)) for m in range(1,NH+1)]; FWT=np.array([[0]*NH,[1]+[0]*(NH-1)]+[fj(K) for K in (3,5,8) if K<=NH]); GH=.05; SA=int(os.environ.get('SA','768')); NG=200
FWT=FWT[[int(c) for c in os.environ.get('WT','01234'[:len(FWT)])]]
def chan(S,sh): al=2*np.pi*((np.arange(S)+.5)/S+sh); return np.array([al*0+1]+[f(6*m*al) for m in range(1,NH+1) for f in (np.cos,np.sin)])
def chist(X,B):
    S=int(os.environ.get('FS','8192')); i=np.arange(S); u=(2*((i*0.6180339887498949)%1)-1)*np.pi/6; hx=1/np.cos(u)**2; w=1/(3*NL); al=2*np.pi*(i+.5)/S; C=chan(S,0.); T=np.r_[1,SH**-.5].astype(fl); o=[]
    for c in C: W=np.array([np.zeros(S)]+[np.pi*np.clip((hx-(s-w/2))/w,0,1)*w*c for s in SH]); lib.setup(S,NL+1,P(al.astype(fl)),P(u.astype(fl)),P(T),P(np.ascontiguousarray(W,fl))); o.append(hist(X)@B)
    return np.stack(o,1)
IU=np.triu_indices(n,1)
def zfeat(X):          # (m, NG) complex: Z = zfeat @ g
    d=X[:,IU[0]]-X[:,IU[1]]; r=np.linalg.norm(d,axis=-1); e=np.exp(6j*np.arctan2(d[...,1],d[...,0])); t=np.minimum(r/GH,NG-1.001); b=t.astype(int); o=np.zeros((len(X),NG),complex); i=np.arange(len(X))[:,None]+0*b
    np.add.at(o,(i,b),e*(1-(t-b))); np.add.at(o,(i,b+1),e*(t-b)); return o
LOC=int(os.environ.get('LOC','0'))     # 1: candidates are the phases of Z and of the n local sums Z_k
def phases(X,g):
    if not LOC: z=(zfeat(X)@g)[:,None]
    else:
        d=X[:,:,None]-X[:,None]; r=np.linalg.norm(d,axis=-1); e=np.exp(6j*np.arctan2(d[...,1],d[...,0]))*np.interp(np.minimum(r/GH,NG-1.001),np.arange(NG),g)*(1-np.eye(X.shape[1])); z=e.sum(2); z=np.concatenate([z,z.sum(1)[:,None]/2],1)
    return z/(abs(z)+1e-12)
def wts(X,g): Zs=phases(X,g); return np.concatenate([wt1(X,Zs[:,c]) for c in range(Zs.shape[1])],1)
def wt1(X,z): return np.stack([np.concatenate([np.ones((len(X),1))]+[ (w[m-1]*z.conj()**m).view(float).reshape(-1,2) for m in range(1,NH+1)],1) for w in FWT],1)     # (m, NW, NC)
def main():
    rng=np.random.default_rng(int(os.environ.get('SEED','1'))); end=time.time()+3600*hrs; dmin=float(os.environ.get('DMIN','2e-4')); tag=os.environ.get('TAG','rule%s%d'%(cls,n)); B=run.basis(cls,n); A,b=run.valid(B,n,50.); cc=const(n)
    X=starts(300,n,rng)
    for f in sys.argv[4:]: Y=np.load(f)['X'][:400]; X=np.concatenate([X,Y]) if Y.shape[1]==n else X
    X=X[dm(X)>dmin]; F=chist(X,B); q=None; it=0; W=np.tile(np.eye(NC)[0],(len(X),1)); g=np.zeros(NG)
    while time.time()<end:
        for z in range(3 if it==0 else 2):
            r=solveB(np.einsum('mcld,mc->mld',F,W),A,b,cc)
            if r is None: return
            q,t=r; E=np.einsum('mcld,ld->mc',F,q); v0=cc+E[:,0]
            if it%5==0:           # refit g: first mode of G by pair sums, weight on hard sets, smooth
                a1=E[:,1]-1j*E[:,2]; ph=zfeat(X); w=np.exp(-(v0-v0.min())/1500.); w=w/w.sum(); D2=np.diff(np.eye(NG),axis=0); M=(ph.conj().T*w)@ph; M=M.real; g=np.linalg.solve(M+1e-3*np.trace(M)/NG*(D2.T@D2)+1e-5*np.trace(M)/NG*np.eye(NG),((ph.conj().T*w)@a1).real)
            WW=wts(X,g); vv=cc+np.einsum('mwc,mc->mw',WW,E); j=vv.argmax(1); W=WW[np.arange(len(X)),j]; v=vv.max(1)
        C=chan(SA,(s0:=rng.uniform())).astype(fl); setup(SA,(s0,rng.uniform())); lib.channels(NC,P(np.ascontiguousarray(C))); lib.rule(NG,CF(GH),P(g.astype(fl)),len(FWT),NH,P(np.ascontiguousarray(FWT,fl)))
        m=48; Z=starts(m,n,rng) if it%4==0 else mix(m,n,rng,X[np.argsort(v)[:300]]); nb=m//4 if it%2 else 3*m//4; a=np.argsort(v)[:nb]; Z[:nb]=X[a]+rng.normal(0,1,Z[:nb].shape)*np.exp(rng.uniform(np.log(1e-4),np.log(1e-1),(nb,1,1))); Z=Z[dm(Z)>dmin]
        Z,e=anneal(Z,q@B.T,7 if LOC else 6,int(os.environ.get('STEPS','1200')),float(rng.choice([.01,.03])) if it%2 else 1e-3,1e-4,float(rng.choice([3.5,5,7])),int(rng.integers(1e6)),dmin)
        f=chist(Z,B); E=np.einsum('mcld,ld->mc',f,q); ww=wts(Z,g); vv=cc+np.einsum('mwc,mc->mw',ww,E); j=vv.argmax(1); X=np.concatenate([X,Z]); F=np.concatenate([F,f]); W=np.concatenate([W,ww[np.arange(len(Z)),j]]); vz=vv.max(1); v=np.r_[v,vz]; it+=1; z=Z[vz.argmin()]
        if len(X)>1200: k=np.argsort(v)[:800]; X=X[k]; F=F[k]; W=W[k]; v=v[k]
        print('it',it,'lp %.0f'%t,'pool %.0f found %.0f med %.0f'%(v.min(),vz.min(),np.median(vz)),'annealer check %.1f'%abs(cc+e*1e4-vz).max(),'uses',np.bincount(j%len(FWT),minlength=len(FWT)),'diam %.2f dmin %.3f'%(np.linalg.norm(z[:,None]-z,axis=-1).max(),dm(z[None])[0]),flush=True); np.savez('out/%s.npz'%tag,X=X,G=v,tab=q@B.T,g=g)
if __name__=='__main__': main()
