"""proj.py: can the pair averages be replaced by one-distance tables?  A positive semidefinite quadratic part of q is bounded below by its projection
to the angular frequencies |m| <= m0 (rotation alpha, for every direction u): E|v.(M,N)|^2 >= E|P v.(M,N)|^2, and P(M) is a sum over partners of
e^{i m phi_j} times a function of the distance r_j alone.  LP for q with such a quadratic part, on the pools of hard sets (an upper bound of what is possible)."""
import lp, torch; from lp import *
torch.set_num_threads(int(os.environ.get('OMP_NUM_THREADS','8'))); C=ctypes.CDLL(H+'/cnt.so'); setup.__globals__['lib']=C; n=15; f4=np.float32; NA,NU=1024,24; S=NA*NU; K=int(os.environ.get('K','700'))
u=np.repeat((np.arange(NU)+.5)/NU*np.pi/6,NA); a=np.tile((np.arange(NA)+.5)/NA*2*np.pi,NU); setup.__globals__['samples']=lambda S,sh=0:(a,u); L=setup(S)
W=np.zeros((L,NU)); hx=1/np.cos(u[::NA])**2
for l,(t,s,_) in enumerate(lp.LV):
    if t=='hi': W[l]=np.pi*np.clip((hx-(s-1/72))*36,0,1)/36
X=[]
for f,k in (('run_w15_1.npz',K),('run_w15_3.npz',K//2),('run_p15.npz',K//2)): z=np.load(f); X.append(z['X'][:k])
X=np.concatenate(X); dm=(np.linalg.norm(X[:,:,None]-X[:,None],axis=-1)+9*np.eye(n)).min((1,2)); X=np.ascontiguousarray(X[dm>2e-4]); print(len(X),'sets',flush=True)
MS=[0,2,4,8,16,32,64,128,256,512]; hi=[l for l in range(L) if lp.LV[l][0]=='hi']; Wt=torch.tensor(W,dtype=torch.float32)
lin=np.zeros((len(X),L,3)); quad=np.zeros((len(MS),len(X),L,3)); B=8
for t in range(0,len(X),B):
    x=np.ascontiguousarray(X[t:t+B]); o=np.zeros((len(x),n,L,S),np.uint8); C.counts(len(x),n,P(x),P(o)); T=torch.from_numpy(o).float().reshape(len(x)*n,L,NU,NA); F=torch.fft.rfft(T)/NA; F[...,1:-1]*=2**.5
    me=F[...,0].real; lin[t:t+B,:,0]=n*W.sum(1)/NU; lin[t:t+B,:,1]=(me[:,:1]*Wt).sum(2).reshape(len(x),n,L).sum(1)/NU; lin[t:t+B,:,2]=(me*Wt).sum(2).reshape(len(x),n,L).sum(1)/NU
    for i,Z in enumerate((F[:,:1].abs()**2,(F[:,:1]*F.conj()).real,F.abs()**2)):
        c=torch.cumsum(Z,-1)
        for j,m in enumerate(MS): quad[j,t:t+B,:,i]=((c[...,m]*Wt).sum(2)/NU).reshape(len(x),n,L).sum(1)
lin*=1e4; quad*=1e4; np.savez('proj_feat.npz',lin=lin,quad=quad,X=X)
# LP: q = c0 + c1 M + c2 N + sum_v w_v (v0 M + v1 N)^2, w_v >= 0, valid for 0 <= N <= M, M >= 1
an=np.pi*np.arange(48)/48; V=np.c_[np.cos(an),np.sin(an)]; Vq=np.c_[V[:,0]**2,2*V[:,0]*V[:,1],V[:,1]**2]; D=3+len(V); MN=np.array([(M,N) for M in range(1,n) for N in range(M+1)])
A1=np.c_[np.ones(len(MN)),MN,(MN@V.T)**2]; b1=(MN[:,1]>=1)*1.
def run(q3,free=False):
    F=[];  
    for l in hi: F.append(np.c_[lin[:,l],q3[:,l,0:1]*Vq[:,0]+q3[:,l,1:2]*Vq[:,1]+q3[:,l,2:3]*Vq[:,2]])
    F=np.concatenate(F,1); from scipy.sparse import block_diag,hstack,csr_matrix,vstack
    A=hstack([block_diag([A1]*len(hi)),csr_matrix((len(A1)*len(hi),1))]); b=np.tile(b1,len(hi)); G=hstack([csr_matrix(-F),csr_matrix(np.ones((len(F),1)))])
    bd=([(-50,50)]*3+[(-50 if free else 0,50)]*len(V))*len(hi)+[(None,None)]
    r=linprog(np.r_[np.zeros(F.shape[1]),-1],A_ub=vstack([G,A]).tocsr(),b_ub=np.r_[np.full(len(F),const(n)),b],bounds=bd,method='highs'); return -r.fun,r.x[:-1].reshape(len(hi),-1)
print('any quadratic, exact pair averages: %.0f'%run(quad[-1],True)[0],flush=True)
for j,m in enumerate(MS):
    v,q=run(quad[j]); print('semidefinite, |m| <= %d: %.0f'%(m,v),flush=True)
