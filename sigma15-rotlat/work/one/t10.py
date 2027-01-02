from cells_ import *; import time,sys
exec(open(H+'/t3.py').read().split('rng=')[0].split('from cells_ import *')[1])
L=C.CDLL(H+'/libcell6.so'); rng=np.random.default_rng(1); X=rng.random((1200,2)); X[:,1]/=3; X=X[3*X[:,1]<=X[:,0]]; U=rng.random(X.shape)-.5; base=0; pass; base=np.array([brute(x,y,60000)[0] for x,y in X])
for h in map(float,sys.argv[2].split(',')):
  b2=np.array([brute(x+u*h,y+v*h/2,60000)[0] for (x,y),(u,v) in zip(X,U)])
  for tX in map(float,sys.argv[1].split(',')):
    o=np.zeros((len(X),14)); t=time.time(); [L.cell6_(d(x),d(y),d(h/2),d(h/4),Pt(W),d(tX),3,int(sys.argv[3]),0,1,Pt(o[i])) for i,(x,y) in enumerate(X)]; t=(time.time()-t)/len(X)*1e6; m=o.mean(0); e=o[:,0]-base; f=o[:,0]+o[:,1]*U[:,0]*h+o[:,2]*U[:,1]*h/2-b2
    print('%.6f %g loss %.4f med %.4f 90%% %.3f 99%% %.3f max %.2f; inside %.4f min %.4f evals %.0f'%(h,tX,e.mean(),np.median(e),*np.quantile(e,(.9,.99)),e.max(),f.mean(),f.min(),m[3]),'pieces small %.1f lin %.1f zero %.1f edge %.1f const %.1f | loss'%tuple(m[4:9]),m[9:].round(4),'%.0fus'%t,flush=True)
