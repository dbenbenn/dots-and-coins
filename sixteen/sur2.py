"""sur2.py SECONDS POOL...: joint LP for a TRIANGLE inequality with a cubic start: phi_l cubic in (M,N), valid ray by ray; its three-partner part bounded below after averaging,
E[cubic form of (x1,x2,x3)] >= E[quadratic forms v_l in the counts among the three] + grid part u(x1,x2)+u(x1,x3)+u(x2,x3).
Cuts: triples found by climbing. No cubic part = the old quadratic class, so the value is never below that class on the same pool. env NOGRID=1: no grid part."""
import sys,os; secs_=float(sys.argv[1]); POOLS=sys.argv[2:]; os.environ.setdefault('GRID','a'); sys.argv=['x','out/F16.npz','0']
from sur import *
secs=secs_
NOG=int(os.environ.get('NOGRID','0')); st3=[(m,k) for m in range(4) for k in range(m+1)]; m_,n_=np.array(st3,float).T; w=np.pi/(3*NL)*1e4
cub=lambda M,N:np.stack([C3(M),N*C2(M-1)*(M>=1),C2(N)*(M-2),C3(N)],-1)          # sums over triples of partners: CCC, CCA (3 orders), CAA, AAA
low=lambda M,N:np.stack([M,N,C2(M),N*(M-1)*(M>=1),C2(N)],-1)                         # sums over single partners and pairs: C, A, CC, CA (both orders), AA
def lift(M,N): return np.stack([91*M,91*N,13*C2(M),13*N*(M-1)*(M>=1),13*C2(N)],-1)    # sum over all triples of 15 partners of low(counts in the triple)
CN=455.
Mf,Nf=MM.astype(float),NN.astype(float); ok=(MM<16)&(NN<=MM); PH=np.concatenate([np.ones((1024,1)),low(Mf,Nf),cub(Mf,Nf)],1)*ok[:,None]     # phi = PH @ p, 10 per ring
SC=np.array([1,15,15,105,210,105,455,1365,1365,455.]); PHs=PH/SC
Ac=PHs[[M*32+N for M in range(1,16) for N in range(M+1)]]; bc=np.array([float(N>0) for M in range(1,16) for N in range(M+1)]); Ac=np.vstack([Ac,PHs[:1]]); bc=np.r_[bc,50.]
LF=lift(Mf,Nf)*ok[:,None]; QC=cub(m_,n_)/SC[6:]; QL=low(m_,n_)
# variables: p (NL x 10), v (NL x 5), v0, u (grid)
NP,NV=NL*10,NL*5; ND=NP+NV+1+(0 if NOG else NU)
def setrows(h,R):  # G_u(X) - const
    a=np.einsum('tlc,cd->tld',h,PHs[:, :6]); a=np.concatenate([a,np.zeros((len(h),NL,4))],2).reshape(len(h),-1); b=np.einsum('tlc,cd->tld',h,LF).reshape(len(h),-1)
    o=sp.csr_matrix(np.hstack([a,b,np.full((len(h),1),16*CN)])); return o if NOG else sp.hstack([o,R]).tocsr()
def trirows(Y):    # lower side - T3 <= 0
    o=np.zeros((len(Y),NL,10)); Yc=np.ascontiguousarray(Y,float); LT.h3(len(Y),P(Yc),P(o)); o*=w; a=np.concatenate([np.zeros((len(Y),NL,6)),-np.einsum('tls,sd->tld',o,QC)],2).reshape(len(Y),-1); b=np.einsum('tls,sd->tld',o,QL).reshape(len(Y),-1)
    z=sp.csr_matrix(np.hstack([a,b,np.ones((len(Y),1))])); return z if NOG else sp.hstack([z,rows3(Y)]).tocsr()
def settab(x):     # table for the climber: T3 form minus v forms
    p=x[:NP].reshape(NL,10); v=x[NP:NP+NV].reshape(NL,5); D=NL+2; q=np.zeros((NL+1,D,D,D)); a=np.meshgrid(*[np.arange(D)]*3,indexing='ij'); m=sum((y>=1)*1. for y in a)
    for l in range(NL): k=sum((y>=l+2)*1. for y in a); q[l+1:]+=w*(cub(m,k)/SC[6:]@p[l,6:]-low(m,k)@v[l])
    i=np.arange(8192); S=8192; al=2*np.pi*((i+.5)/S); vv=(2*((i*0.6180339887498949)%1)-1)*np.pi/6; hx=1/np.cos(vv)**2; cap=(SH[None]<hx[:,None]).sum(1).astype(np.int32); LT.setup(S,NL,P(al.astype(fl)),P(vv.astype(fl)),P(np.r_[1,SH**-.5].astype(fl)),P(cap),P(np.ascontiguousarray(q-x[NP+NV],fl)))
if __name__=='__main__':
    rng=np.random.default_rng(int(os.environ.get('SEED','1'))); t0=time.time(); dmin=float(os.environ.get('DMIN','0')); PER=int(os.environ.get('PER','120')); X=np.concatenate([Z[np.argsort(q['G'])][:PER] if 'G' in q.files and len(q['G'])==len(Z) else Z[:PER] for f in POOLS for q in [np.load(f)] for Z in [q['X']] if Z.shape[1]==n]); X=X[dm(X)>dmin]; setup(32768); h=hist(X); R=None if NOG else rowsX(X); SR=setrows(h,R); x=np.zeros(ND); settab(x); Y=triples(5000,rng,X); A=trirows(Y); it=0; BL=sp.block_diag([Ac]*NL)
    # check: with v = 0 and u = 0 the split reproduces the lower part of phi
    while time.time()-t0<secs:
        U=sp.vstack([sp.hstack([-SR/1e3,np.ones((len(X),1))]),sp.hstack([A,sp.csr_matrix((A.shape[0],1))]),sp.hstack([BL,sp.csr_matrix((BL.shape[0],ND+1-NP))])]).tocsr(); tl=time.time(); bb=np.r_[np.full(len(X),const(n)/1e3),np.zeros(A.shape[0]),np.tile(bc,NL)]
        r=linprog(np.r_[np.zeros(ND),-1],A_ub=U,b_ub=bb,bounds=[(-1e3,1e3)]*ND+[(None,None)],method='highs-ipm',options=dict(time_limit=400.)); tl=time.time()-tl
        if r.x is None: print(r.message); break
        x=r.x[:ND]; settab(x); u=np.zeros(NU) if NOG else x[NP+NV+1:]; Z,o=climb(np.r_[triples(int(os.environ.get('NT','8000')),rng,X),Y[rng.integers(0,len(Y),3000)]],u,60,it); bad=o<-1e-3; it+=1; loss=16*455*max(0,-o.min())
        print('it',it,'G_u on the pool %.0f'%(-r.fun*1e3),'(%ds)'%tl,'violated %d, worst %.3f, mean %.4f'%(bad.sum(),o.min(),np.minimum(o,0).mean()),'cubic size %.2f'%abs(x[:NP].reshape(NL,10)[:,6:]).max(),flush=True)
        Y=np.r_[Y,Z[bad]]; A=sp.vstack([A,trirows(Z[bad])]).tocsr()
        if len(Y)>40000: sl=A@x; k=np.argsort(-sl)[:28000]; Y=Y[k]; A=A[k]
        np.savez('out/%s.npz'%os.environ.get('TAG','sur2'),x=x,t=-r.fun*1e3,X=X,Y=Y)
