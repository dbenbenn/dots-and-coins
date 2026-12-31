"""cell.py: how much of G is lost when the pair averages are bounded on cells of radius d around every partner (first order), with the q of q15.npz"""
import lp; from lp import *
C=ctypes.CDLL(H+'/cnt.so'); setup.__globals__['lib']=C; n=15; L=setup(16384); q=np.load('q15.npz')['q'].reshape(-1,6).copy(); f4=np.float32
q[[i for i,v in enumerate(lp.LV) if v[0]!='hi']]=0; cD=q[:,3]; cDN=2*q[:,3]+q[:,4]; cN=q[:,3]+q[:,4]+q[:,5]; print(np.c_[cD,cDN,cN][6:].round(4).tolist())
z=np.load('run_p15.npz'); X=np.concatenate([np.load('run_w15_1.npz')['X'][:200],z['X'][:60]]); dm=(np.linalg.norm(X[:,:,None]-X[:,None],axis=-1)+9*np.eye(n)).min((1,2)); X=np.ascontiguousarray(X[dm>2e-4])
F=feat(X); G=const(n)+F@q.ravel(); print('G min %.0f median %.0f'%(G.min(),np.median(G)))
F=F.reshape(len(X),L,6); print('size of the pair terms: DD+DN %.0f, NN %.0f'%tuple(np.median(np.c_[((F[...,3]-2*F[...,4]+F[...,5]-F[...,1]+F[...,2])*cD+(F[...,4]-F[...,5])*cDN).sum(1),((F[...,5]-F[...,2])*cN).sum(1)],0)))
g=lambda a:P(np.ascontiguousarray(np.maximum(a,0),f4))
for d in (.0005,.001,.002,.005,.01,.02):
    s=''
    for lo,hi in ((0,99),(0,.5),(.5,3),(3,6),(6,99)):
        o=np.zeros((len(X),3)); C.cellloss(len(X),n,P(X),g(cD),g(cDN),P(np.ascontiguousarray(np.minimum(cN,0),f4)),ctypes.c_float(d),P(o),ctypes.c_double(lo),ctypes.c_double(hi)); s+='  r in [%g,%g): %s'%(lo,hi,np.median(o,0).round(0)); 
        if hi==99 and lo==0: s+=' min G %.0f'%(G-o.sum(1)).min()
    print('d',d,s,flush=True)
