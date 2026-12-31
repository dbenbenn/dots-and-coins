"""hybrid.py: exact pair averages only for partners both within R0, one-distance bounds for the other pairs. LP on the pools of hard sets
(no new search, so each value is an upper bound of what the hybrid can do)."""
import lp; from lp import *
lib2=ctypes.CDLL(H+'/q.n.so'); l1=ctypes.CDLL(H+'/q1.n.so'); n=15; lp.lib=lib2; f4=np.float32
P1=np.load('tab1.npz'); X=np.concatenate([np.load(f)['X'][:k] for f,k in (('run_w15_1.npz',1500),('run_w15_3.npz',1000),('run_p15.npz',1500))]); dm=(np.linalg.norm(X[:,:,None]-X[:,None],axis=-1)+9*np.eye(n)).min((1,2)); X=np.ascontiguousarray(X[dm>2e-4]); print(len(X),'sets')
S=32768; a,u=samples(S); setup.__globals__['lib']=lib2; setup(S); L=len(lp.LV); l1.setup1(len(P1['E']),L,ctypes.c_float(1024.),P(np.ascontiguousarray(P1['E'],f4)),P(P1['W'].astype(f4)))
A6,b=validity(n); A=np.zeros((len(A6),L*9)); 
for l in range(L): A[:,9*l:9*l+6]=A6[:,6*l:6*l+6]; A[:,9*l+3:9*l+6]=A6[:,6*l+3:6*l+6]; A[:,9*l+6:9*l+9]=A6[:,6*l+3:6*l+6]
# per level: q0,q1,q2, p (>=0) x 3, -g (<=0) x 3; near pairs get p-g exactly
bd=([(-50,50)]*3+[(0,50)]*3+[(-50,0)]*3)*L
for R0 in (0,1,1.5,2.1,2.7,3.6,4.1,5.4,6.1,8,99):
    o=np.zeros((len(X),L*6)); lib2.featn(len(X),n,P(X),P(o),ctypes.c_float(R0)); g=np.zeros((len(X),L*9)); l1.feat1n(len(X),n,P(X),P(g),ctypes.c_float(R0)); o=o.reshape(-1,L,6)*1e4; g=g.reshape(-1,L,9)*1e4
    F=np.zeros_like(g); F[...,:3]=o[...,:3]; F[...,3:6]=o[...,3:]+g[...,3:6]; F[...,6:9]=o[...,3:]+g[...,6:9]; F=F.reshape(len(X),-1); D=9*L
    r=linprog(np.r_[np.zeros(D),-1],A_ub=np.vstack([np.hstack([-F,np.ones((len(F),1))]),np.hstack([A,np.zeros((len(A),1))])]),b_ub=np.r_[np.full(len(F),const(n)),b],bounds=bd+[(None,None)],method='highs'); print('R0 %.1f  best G on the pool %.0f'%(R0,-r.fun),flush=True)
