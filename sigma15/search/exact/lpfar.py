"""lpfar.py R0 SECS OUT.npz : LP for q (12 levels) and beta of the hybrid inequality against connected AND unconnected sets; new sets by perturbing the worst ones"""
import sys; a_=sys.argv; sys.path[:0]=['exact','box','.']; from far import *; from scipy.optimize import linprog; import time; t0=time.time(); R0,SECS,out=float(a_[1]),float(a_[2]),a_[3]; r1=np.array([R0],f4); rng=np.random.default_rng(int(time.time())); f8=lambda x:P(np.ascontiguousarray(x))
Ss=int(__import__('os').environ.get('S','4096')); i=np.arange(Ss); A_=(2*np.pi*(i+.5)/Ss).astype(f4); U_=((2*((i*.6180339887498949)%1)-1)*np.pi/6).astype(f4); W_=np.array([np.pi*np.clip((1/np.cos(U_.astype(float))**2-(s-1/72))*36,0,1)/36 for s in SH],f4)
def feat(X): X=np.ascontiguousarray(X,float); o=np.zeros((len(X),12*7)); L_.farfeat(len(X),n,P(X),Ss,P(A_),P(U_),12,P(T),f8(W_),1,P(r1),P(o)); return o
lat=np.array([(2*i+j,S3*j) for i in range(-9,10) for j in range(-9,10)],float); rl=np.hypot(*lat.T); L7=lat[rl<2.1]
def groups():
    m=rng.integers(2,16); c=[]; 
    while len(c)<m:
        p=rng.uniform(-27,27,2)
        if np.hypot(*p)<27 and all(np.hypot(*(p-x))>=R0 for x in c): c.append(p)
        elif rng.random()<.001: m=len(c)
    t=rng.integers(4); an=rng.uniform(0,7,16); e=np.exp(rng.uniform(-6,.8)); o=[]
    for i in range(15):
        k=i%max(1,len(c)); z=rng.normal(0,e,2) if t==0 else L7[(i//max(1,len(c)))%7]*rng.choice([1,1,1,1.732]) if t<3 else rng.normal(0,e,2)*(k%2)+L7[rng.integers(7)]*((k+1)%2); C,S_=np.cos(an[k]*(t!=2)),np.sin(an[k]*(t!=2)); o.append(c[k]+np.array([C*z[0]-S_*z[1],S_*z[0]+C*z[1]])+rng.normal(0,1e-3,2))
    return np.array(o)
def walk():
    p=[np.zeros(2)]; k=rng.random()*.6
    for _ in range(14): o=p[rng.integers(len(p))] if rng.random()<k else p[-1]; p.append(o+(L7[1+rng.integers(6)] if rng.random()<.6 else rng.normal(0,1.5,2)))
    return np.array(p)
if __name__=='__main__':
    X=np.concatenate([np.load(f)['X'][:k] for f,k in (('q15.npz',500),('run_u15.npz',300),('run_w15_3.npz',300))]+[[groups() for _ in range(900)],[walk() for _ in range(400)]]); F=feat(X); D=84; Q=np.zeros((12,7))
    AV=[];bV=[]
    for l in range(12):
        for M in range(0,n):
            for N in range(M+1): r=np.zeros(D); r[7*l:7*l+6]=[1,M,N,M*M,M*N,N*N]; AV.append(r); bV.append(1. if N or not M else 0.)          # q(0,0) <= 1 too
        r=np.zeros(D); r[7*l]=1; r[7*l+6]=-1; AV.append(r); bV.append(0.)          # beta >= q(0,0)
    AV,bV=np.array(AV),np.array(bV); bd=([(-50,50)]*6+[(0,50)])*12; FF=lambda F:F*np.tile([1]*6+[-1],12); it=0
    while time.time()-t0<SECS:
        r=linprog(np.r_[np.zeros(D),-1],A_ub=np.vstack([np.hstack([-FF(F),np.ones((len(F),1))]),np.hstack([AV,np.zeros((len(AV),1))])]),b_ub=np.r_[np.full(len(F),c0),bV],bounds=bd+[(None,None)],method='highs'); Q=r.x[:D]; t=-r.fun; g=c0+FF(F)@Q; o=np.argsort(g)[:150]; it+=1
        Y=X[o]; y=g[o]
        for _ in range(6):          # climb down from the worst sets
            h=np.exp(rng.uniform(np.log(1e-3),np.log(2),(len(Y),1,1)))*(rng.random((len(Y),15,1))<rng.choice([.1,.3,1])); Z=Y+rng.normal(0,1,Y.shape)*h; z=c0+FF(feat(Z))@Q; m=z<y; Y[m]=Z[m]; y=np.where(m,z,y)
        N_=np.array([groups() for _ in range(300)]+[walk() for _ in range(100)]); X=np.concatenate([X,Y,N_]); F=np.concatenate([F,feat(Y),feat(N_)]); g=c0+FF(F)@Q; k=np.argsort(g)[:2500]; X,F=X[k],F[k]; print('%4.0fs it %d: LP %.0f, worst found %.0f; a0 %s'%(time.time()-t0,it,t,g.min(),Q.reshape(12,7)[:4,0].round(3)),flush=True); np.savez(out,Q=Q.reshape(12,7),X=X[:1500],t=t,R0=R0)
