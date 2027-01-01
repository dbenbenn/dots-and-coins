"""menu.py CLASS N HOURS [POOL]: how much is gained if the table phi may depend on the set?  env MODE: 3 per set, 1 per point, 2 per point and level.
Menu = optimal tables of single sets / points / (point, level), grown against the adversary; value of a set = the exact optimum over all valid tables (LP), so 'min' is an upper bound of what any menu can guarantee."""
from base import *
import run
from scipy.optimize import linprog
from multiprocessing import Pool
MODE=int(os.environ.get('MODE','2')); cls,n,hrs=sys.argv[1],int(sys.argv[2]),float(sys.argv[3]); CAP=float(os.environ.get('CAP','50')); B=run.basis(cls,n); A,b=run.valid(B,n,CAP); cc=const(n)
def one(h):                                   # h (1024,) -> best table for one level
    s=h.sum()+1e-9; r=linprog(-(h@B)/s,A_ub=A,b_ub=b,bounds=[(None,None)]*B.shape[1],method='highs'); return (B@r.x) if r.x is not None else np.zeros(1024)
def main():
    rng=np.random.default_rng(int(os.environ.get('SEED','1'))); end=time.time()+3600*hrs; dmin=float(os.environ.get('DMIN','2e-4')); MX=int(os.environ.get('MX','48'))
    with Pool(int(os.environ.get('PROCS','6'))) as pool:
        T=np.zeros((0,NL,1024)); best=1e9; it=0; tag=os.environ.get('TAG','menu')
        setup(16384); Y=np.concatenate([np.load(f)['X'][-400:] for f in sys.argv[4:]]) if len(sys.argv)>4 else starts(100,n,rng); X=Y[rng.permutation(len(Y))[:12]]
        X=X[dm(X)>dmin]; keep=[]
        while time.time()<end:
            setup(16384); F=hist(X,1)         # (m,n,NL,1024)
            G=F.sum(1)[:,None] if MODE==3 else F
            I=[(i,k,l) for i in range(len(X)) for k in range(G.shape[1]) for l in range(NL)]
            tabs=np.array(pool.map(one,[G[i] for i in I],chunksize=32)).reshape(len(X),G.shape[1],NL,1024)
            v=cc+(tabs*G).sum((1,2,3)); keep+=[(x,y) for x,y in zip(v,X)]; keep.sort(key=lambda z:z[0]); keep=keep[:200]
            T=np.concatenate([T,tabs.reshape(-1,NL,1024)])
            # prune the menu to tables that are used on the pool of features
            f=G.reshape(-1,NL,1024); 
            if it==0: ref=f
            else: ref=np.concatenate([ref,f])[-3000:]
            E=np.einsum('ild,kld->ikl',T,ref,optimize=True)
            if MODE==2:                       # per level choose the most useful tables
                use=[]
                for l in range(NL):
                    e=E[:,:,l]; cur=np.full(e.shape[1],-1e9); s=[]
                    for _ in range(MX): j=int(np.maximum(e,cur).sum(1).argmax()); s.append(j); cur=np.maximum(cur,e[j])
                    use.append(T[s,l])
                T=np.stack(use,1)
            else:
                e=E.sum(2); cur=np.full(e.shape[1],-1e9); s=[]
                for _ in range(min(MX,len(T))):
                    g=np.maximum(e,cur).sum(1); j=int(g.argmax()); s.append(j); cur=np.maximum(cur,e[j])
                T=T[sorted(set(s))]
            it+=1; print('it',it,'optimum on new sets: min %.1f med %.1f'%(v.min(),np.median(v)),'best so far %.1f'%keep[0][0],'dmin %.3f diam %.3f'%(dm(keep[0][1][None])[0],np.linalg.norm(keep[0][1][:,None]-keep[0][1],axis=-1).max()),'menu',len(T),flush=True)
            np.savez('out/%s.npz'%tag,X=np.array([y for _,y in keep]),v=np.array([x for x,_ in keep]),T=T)
            setup(512,rng.uniform(0,1,2)); m=24; Z=starts(m,n,rng); K=np.array([y for _,y in keep]); nb=m//2; Z[:nb]=K[rng.integers(0,min(len(K),30),nb)]+rng.normal(0,1,(nb,n,2))*np.exp(rng.uniform(np.log(1e-4),np.log(1e-1),(nb,1,1)))
            Z=Z[dm(Z)>dmin]; X,e=anneal(Z,T,MODE,int(os.environ.get('STEPS','600')),float(rng.choice([.003,.01,.03])),1e-4,float(rng.choice([3.5,5,7])),int(rng.integers(1e6)),dmin)
main()
