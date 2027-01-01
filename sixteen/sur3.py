"""sur3.py SECONDS START.npz: sur2.py with an adversary: sets X found by annealing against the current triangle inequality are added to the LP together with new triples.
Final value of an iterate = least G_u over sets found, minus the loss from the remaining violation of the triple inequality (16 x 455 x worst violation is the crude bound)."""
import sys,os; A_=sys.argv[:]; secs3=float(A_[1]); st=A_[2]; sys.argv=['x','0']
from sur2 import *
from gens import mix
def unpack(x): p=x[:NP].reshape(NL,10); v=x[NP:NP+NV].reshape(NL,5); return PHs[:, :6]@p[:, :6].T+LF@v.T,x[NP+NV],x[NP+NV+1:]
def value(X,x,S=32768):
    setup(S); h=hist(X); return const(n)+setrows(h,rowsX(X))@x,h
if __name__=='__main__':
    rng=np.random.default_rng(int(os.environ.get('SEED','1'))); t0=time.time(); d=np.load(st); X=d['X']; Y=d['Y']; x=d['x']; dmin=float(os.environ.get('DMIN','2e-4')); X=X[dm(X)>dmin]; tag=os.environ.get('TAG','sur3'); BL=sp.block_diag([Ac]*NL)
    v,h=value(X,x); SR=setrows(h,rowsX(X)); settab(x); A=trirows(Y); it=0; print('start: pool',round(v.min()),'triples',len(Y),flush=True)
    while time.time()-t0<secs3:
        # adversary
        T,v0,u=unpack(x); setup(1024,rng.uniform(0,1,2)); lib.grid(NR,P(RN.astype(fl)),NT,P(TH.astype(fl)),P((13*u/1e4).astype(fl))); v=const(n)+SR@x; m=int(os.environ.get('BATCH','48')); Z=mix(m,n,rng,X[np.argsort(v)[:300]]); k=np.argsort(v)[:m//2]; Z[:len(k)]=X[k]+rng.normal(0,1,(len(k),n,2))*np.exp(rng.uniform(np.log(1e-4),np.log(1e-1),(len(k),1,1))); Z=Z[dm(Z)>dmin]
        Z,e=anneal(Z,T.T,0,int(os.environ.get('STEPS','700')),float(rng.choice([.003,.01,.03])),1e-4,7.,int(rng.integers(1e6)),dmin); lib.grid(0,None,0,None,None); vz,hz=value(Z,x); chk=abs(const(n)+16*CN*v0+e*1e4-vz).max(); X=np.concatenate([X,Z]); SR=sp.vstack([SR,setrows(hz,rowsX(Z))]).tocsr()
        # triples
        settab(x); Q,o=climb(np.r_[triples(8000,rng,Z),Y[rng.integers(0,len(Y),4000)]],u,60,it); bad=o<-1e-3; it+=1
        print('it',it,'sets: pool %.0f found %.0f med %.0f (annealer check %.0f) diam %.2f dmin %.3f'%(v.min(),vz.min(),np.median(vz),chk,np.linalg.norm(Z[vz.argmin()][:,None]-Z[vz.argmin()],axis=-1).max(),dm(Z[vz.argmin()][None])[0]),'| triples: violated %d worst %.3f'%(bad.sum(),o.min()),end=' ',flush=True)
        Y=np.r_[Y,Q[bad]]; A=sp.vstack([A,trirows(Q[bad])]).tocsr()
        if len(Y)>90000: s=A@x; k=np.argsort(-s)[:60000]; Y=Y[k]; A=A[k]
        if len(X)>3000: s=SR@x; k=np.argsort(s)[:2000]; X=X[k]; SR=SR[k]
        tl=time.time(); xo=x; s1=A@x; s2=SR@x; I=np.argsort(-s1)[:7000]; J=np.argsort(s2)[:500]; zz=0
        for zz in range(12):       # lazy rows: solve on the nearly active ones, add what the full stock violates
            U=sp.vstack([sp.hstack([-SR[J]/1e3,np.ones((len(J),1))]),sp.hstack([A[I],sp.csr_matrix((len(I),1))]),sp.hstack([BL,sp.csr_matrix((BL.shape[0],ND+1-NP))])]).tocsr()
            r=linprog(np.r_[np.zeros(ND),-1],A_ub=U,b_ub=np.r_[np.full(len(J),const(n)/1e3),np.zeros(len(I)),np.tile(bc,NL)],bounds=[(-1e3,1e3)]*ND+[(None,None)],method='highs-ipm',options=dict(time_limit=300.))
            if r.x is None: break
            x=r.x[:ND]; t=-r.fun*1e3; s1=A@x; s2=const(n)+SR@x; i1=np.where(s1>2e-3)[0]; j1=np.where(s2<t-20)[0]
            if len(i1)==0 and len(j1)==0: break
            I=np.union1d(I[np.argsort(-s1[I])[:9000]],i1[np.argsort(-s1[i1])[:2500]]); J=np.union1d(J,j1[np.argsort(s2[j1])[:300]])
        if r.x is None: print(r.message); break
        x=r.x[:ND]; print('| LP %.0f (%ds, %d solves)'%(-r.fun*1e3,time.time()-tl,zz+1),flush=True); np.savez('out/%s.npz'%tag,x=x,t=-r.fun*1e3,X=X,Y=Y)
