"""rotlp.py CLASS N HOURS KIND [POOL]: averages with a rotation weight chosen per set. KIND 1: weight 1 + cos(6(alpha - phase)), best phase; w: best of 12 windows of 5 degrees (6-fold); 0: uniform.
One universal table; LP alternates with the choice of the weight. The least value found by the adversary is what counts."""
from base import *
import run
from gens import mix
cls,n,hrs,kind=(sys.argv[1],int(sys.argv[2]),float(sys.argv[3]),sys.argv[4]) if __name__=='__main__' else ('q',16,0.,'1'); NC={'0':1,'1':3,'w':12}[kind]; fl=np.float32
def chan(S,sh):
    al=2*np.pi*((np.arange(S)+.5)/S+sh); 
    if kind=='0': return np.ones((1,S))
    if kind=='1': return np.array([al*0+1,np.cos(6*al),np.sin(6*al)])
    b=(((al*6/(2*np.pi))%1)*12).astype(int)%12; return np.array([(b==c)*12. for c in range(12)])
def csetup(S,sh=(0.,0.)): setup(S,sh); C=chan(S,sh[0]).astype(fl); lib.channels(NC,P(np.ascontiguousarray(C))); return C
def chist(X,B):        # (m, NC, NL, basis)
    S=int(os.environ.get('FS','8192')); i=np.arange(S); u=(2*((i*0.6180339887498949)%1)-1)*np.pi/6; hx=1/np.cos(u)**2; w=1/(3*NL); al=2*np.pi*(i+.5)/S; C=chan(S,0.); T=np.r_[1,SH**-.5].astype(fl); o=[]
    for c in C:
        W=np.array([np.zeros(S)]+[np.pi*np.clip((hx-(s-w/2))/w,0,1)*w*c for s in SH]); lib.setup(S,NL+1,P(al.astype(fl)),P(u.astype(fl)),P(T),P(np.ascontiguousarray(W,fl))); o.append(hist(X)@B)
    return np.stack(o,1)
def weights(F,q,cc):   # best weight per set: (m, NC) and value
    e=np.einsum('mcld,ld->mc',F,q)
    if kind=='1': r=np.hypot(e[:,1],e[:,2])+1e-9; w=np.stack([r*0+1,e[:,1]/r,e[:,2]/r],1)
    else: w=np.eye(NC)[e.argmax(1)]
    return w,cc+(w*e).sum(1)
def main():
    rng=np.random.default_rng(int(os.environ.get('SEED','1'))); end=time.time()+3600*hrs; dmin=float(os.environ.get('DMIN','2e-4')); tag=os.environ.get('TAG','r%s%s%d'%(kind,cls,n)); B=run.basis(cls,n); A,b=run.valid(B,n,float(os.environ.get('CAP','50'))); cc=const(n)
    X=starts(300,n,rng)
    for f in sys.argv[5:]: Y=np.load(f)['X'][:300,:n]; X=np.concatenate([X,Y]) if Y.shape[1]==n else X
    X=X[dm(X)>dmin]; F=chist(X,B); W=np.zeros((len(X),NC)); W[:]=1/NC if kind=='w' else np.eye(NC)[0]; it=0; pin=np.linalg.pinv(B)
    while time.time()<end:
        for z in range(4 if it%4==0 else 2):
            Fw=np.einsum('mcld,mc->mld',F,W); r=solveB(Fw,A,b,cc); 
            if r is None: return
            q,t=r; W,v=weights(F,q,cc)
        T=q@B.T; csetup(512 if kind!='w' else 1536,rng.uniform(0,1,2)); m=48; Z=starts(m,n,rng) if it%4==0 else mix(m,n,rng,X[np.argsort(v)[:300]]); nb=m//4 if it%2 else 3*m//4; a=np.argsort(v)[:nb]; Z[:nb]=X[a]+rng.normal(0,1,Z[:nb].shape)*np.exp(rng.uniform(np.log(1e-4),np.log(1e-1),(nb,1,1))); Z=Z[dm(Z)>dmin]
        Z,e=anneal(Z,T,4 if kind=='1' else 5,int(os.environ.get('STEPS','1200')),float(rng.choice([.01,.03])) if it%2 else 1e-3,1e-4,float(rng.choice([3.5,5,7])),int(rng.integers(1e6)),dmin)
        f=chist(Z,B); w,vz=weights(f,q,cc); X=np.concatenate([X,Z]); F=np.concatenate([F,f]); W=np.concatenate([W,w]); v=np.r_[v,vz]; it+=1; z=Z[vz.argmin()]
        if len(X)>1200: k=np.argsort(v)[:800]; X=X[k]; F=F[k]; W=W[k]; v=v[k]
        print('it',it,'lp %.0f'%t,'pool %.0f found %.0f med %.0f'%(v.min(),vz.min(),np.median(vz)),'diam %.2f dmin %.3f'%(np.linalg.norm(z[:,None]-z,axis=-1).max(),dm(z[None])[0]),flush=True); np.savez('out/%s.npz'%tag,X=X,G=v,tab=T)
def solveB(F,A,b,cc):
    import scipy.sparse as sp; from scipy.optimize import linprog
    m,l,D=F.shape; U=sp.vstack([sp.hstack([sp.csr_matrix(-F.reshape(m,-1)/1e3),np.ones((m,1))]),sp.hstack([sp.block_diag([A]*l),sp.csr_matrix((l*len(A),1))])]).tocsr()
    r=linprog(np.r_[np.zeros(l*D),-1],A_ub=U,b_ub=np.r_[np.full(m,cc/1e3),np.tile(b,l)],bounds=[(None,None)]*(l*D+1),method='highs-ipm')
    if r.x is None: print('LP',r.message); return None
    return r.x[:-1].reshape(l,D),-r.fun*1e3
if __name__=="__main__": main()
