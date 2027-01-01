from base import *
np.set_printoptions(precision=1,suppress=True,linewidth=200)
d=np.load('../fifteen/run_w16s.npz'); F=d['F'];q=d['q'];X=d['X']; g=const(16)+F@q; o=np.argsort(g)[:400]; X=X[o]; g=g[o]
setup(65536); t=time.time(); h=hist(X); print('t',time.time()-t)
Q=q.reshape(-1,6)[6:]; B=np.stack([MM*0+1,MM,NN,MM*MM,MM*NN,NN*NN],1)
G=const(16)+np.einsum('tlc,lc->t',h,Q@B.T); print('check',abs(G-g).max())
exact=const(16)+(h*STEP).sum((1,2)); m0=h[:,:,0].sum(1); C=cov(X); print('exact',exact[:20],'\ncov  ',C[:20],'\nM=0  ',m0[:20]); print('min exact',exact.min(),np.sort(m0)[:10])
diam=np.linalg.norm(X[:,:,None]-X[:,None],axis=-1).max((1,2)); print('diam',np.histogram(diam,[0,.01,.1,1,2,3,4,5,6,8,12]))
i=np.where(diam>1)[0][0]; print('spread set',i,G[i]); hh=h[i].sum(0).reshape(16,16); print(hh[:16,:16]); print('loss', ((STEP-Q@B.T)*h[i]).sum(0).reshape(16,16))
