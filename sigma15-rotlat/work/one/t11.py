import sys; A=sys.argv; sys.argv=['','.001','1e-4','12']
from t10 import *
LB=C.CDLL(H+'/libcellB.so'); base=np.array([brute(x,y,60000)[1] for x,y in X]); print('mean',base.mean())
for h in (1e-8,1/2048,1/1024,1/512):
  b2=np.array([brute(x+u*h,y+v*h/2,60000)[1] for (x,y),(u,v) in zip(X,U)])
  for lm,lx,tol,gp in ((3,9,1e-3,.02),(3,11,1e-3,.02),(3,10,3e-4,.01),(3,12,3e-4,.01),(3,12,1e-4,.005),(3,14,3e-5,.003)):
    o=np.zeros((len(X),2)); t=time.time(); [LB.cellB_(d(x),d(y),d(h/2),d(h/4),Pt(W),lm,lx,d(tol),d(gp),Pt(o[i])) for i,(x,y) in enumerate(X)]; t=(time.time()-t)/len(X)*1e6; e=o[:,0]-base; f=o[:,0]-b2; print('%.6f %d %d %g %g loss %.5f med %.5f 99%% %.4f max %.3f min inside %.6f evals %.0f %.0fus'%(h,lm,lx,tol,gp,e.mean(),np.median(e),np.quantile(e,.99),e.max(),f.min(),o[:,1].mean(),t),flush=True)
