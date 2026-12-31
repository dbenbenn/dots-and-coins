import sys; sys.path[:0]=['.','box']; import lp; from lpfine import *; from lp import samples
X=np.concatenate([np.load(f)['X'] for f in ('q15.npz','run_u15.npz','run_w15_3.npz')]); D=np.linalg.norm(X[:,:,None]-X[:,None],axis=-1).max((1,2)); q0=np.load('q15.npz')['q'].reshape(-1,6)[-12:].ravel(); c0=const(15)
print('q15 q shape',np.load('q15.npz')['q'].shape,'c0',c0,'n clusters',(D<.1).sum(),'min D',D.min())
bd=fsetup(8192); G=c0+ffeat(X,bd)@q0; w=np.argsort(G)[:6]; print('worst idx',w,'D',D[w],'G',G[w].round())
Y=X[w]
for S in (2048,8192,32768,131072):
    bd=fsetup(S); print('S',S,'fine G',(c0+ffeat(Y,bd)@q0).round())
def brute(X,S=65536):
    al,u=samples(S,(0.,0.)); hx=1/np.cos(u)**2; return al,u,hx
print('per band contributions, fine:'); f=ffeat(Y[:1],bd)[0]*q0; print(f.reshape(12,6).round(0))
