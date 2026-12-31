"""lpfine.py: the LP for q with the level bands resolved (first band in geometric sub-bands): value of the old q on the pool, and the new optimum on the same pool. Same validity conditions as lp.py."""
import sys,os,time; sys.path.insert(0,'.'); a=sys.argv; import lp; from lp import *; n=15
def fsetup(S,sh=(0.,0.)):
    """levels: 0 = M, then sub-bands; returns the band of each"""
    al,u=samples(S,sh); hx=1/np.cos(u)**2; W=[np.zeros(S)]; T=[1.]; bd=[-1]
    for b in range(12):
        ed=b/36+(np.r_[0,2.**-np.arange(8,-1,-1)] if b==0 else np.linspace(0,1,3))/36
        for lo,hi in zip(ed[:-1],ed[1:]): W.append(np.pi*np.clip(hx-1-lo,0,hi-lo)); T.append((1+(lo+hi)/2)**-.5); bd.append(b)
    f=np.float32; W=np.array(W,f); T=np.array(T,f); lib.setup(S,len(T),P(al.astype(f)),P(u.astype(f)),P(T),P(np.ascontiguousarray(W))); return np.array(bd)
def ffeat(X,bd):
    X=np.ascontiguousarray(X,float); o=np.zeros((len(X),len(bd)*6)); lib.feat(len(X),15,P(X),P(o),0); o=o.reshape(len(X),-1,6)*1e4; return np.stack([o[:,bd==b].sum(1) for b in range(12)],1).reshape(len(X),-1)
MN=[(M,N) for M in range(1,n) for N in range(M+1)]; A1=np.array([[1,M,N,M*M,M*N,N*N] for M,N in MN],float); b1=np.array([1. if N else 0. for M,N in MN])
def solve(F,c0,F2=None):
    m=len(F); A=np.zeros((12*len(A1),73)); b=np.tile(b1,12)
    for l in range(12): A[l*len(A1):(l+1)*len(A1),6*l:6*l+6]=A1
    r=linprog(np.r_[np.zeros(72),-1],A_ub=np.vstack([np.hstack([-F,np.ones((m,1))]),A]),b_ub=np.r_[np.full(m,c0),b],bounds=[(-50,50)]*72+[(None,None)],method='highs'); assert r.status==0,r.message; return r.x[:72],-r.fun
if __name__=='__main__':
    X=np.concatenate([np.load(f)['X'] for f in ('q15.npz','run_u15.npz','run_w15_3.npz')]); dm=(np.linalg.norm(X[:,:,None]-X[:,None],axis=-1)+9*np.eye(15)).min((1,2)); X=X[dm>2e-4]; print(len(X),'sets with distinct points'); q0=np.load('q15.npz')['q'].reshape(-1,6)[-12:].ravel(); c0=const(n); t=time.time(); bd=fsetup(8192); D=np.linalg.norm(X[:,:,None]-X[:,None],axis=-1).max((1,2))
    F=ffeat(X,bd); G=c0+F@q0; print('features %.0fs; old q, bands resolved: G >= %.0f (per triangle %.2f), clusters < .1: %.0f, others: %.0f'%(time.time()-t,G.min(),-G.min()/455,G[D<.1].min(),G[D>=.1].min()),flush=True)
    act=np.argsort(G)[:1500]
    for it in range(12):
        q,v=solve(F[act],c0); g=c0+F@q; new=np.setdiff1d(np.argsort(g)[:600],act)
        print('  LP %d sets: t %.0f, least on the pool %.0f (%.0fs)'%(len(act),v,g.min(),time.time()-t),flush=True)
        act=np.r_[act,new]
        if g.min()>v-3: break
    print('new q: G >= %.0f = %.2f per triangle; clusters %.0f'%(g.min(),-g.min()/455,g[D<.1].min())); np.savez('box/qnew0.npz',q=q,X=X[act],t=v); Q=q.reshape(12,6); Q0=q0.reshape(12,6); f=lambda Q:np.stack([Q[:,3],2*Q[:,3]+Q[:,4],Q[:,3]+Q[:,4]+Q[:,5]]).round(4); print('DD, DN, NN coefficients old'); print(f(Q0)); print('new'); print(f(Q))
