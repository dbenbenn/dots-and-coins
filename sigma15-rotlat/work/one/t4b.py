import t3
from t6 import *
import time
def c3(x,y,h1,h2,tJ,tX,l0,l1): st=np.zeros(3,np.int64); return (L2.cell2(d(x),d(y),d(h1),d(h2),Pt(W),d(tJ),d(tX),l0,l1,Pt(st)),*st)
rng=np.random.default_rng(1); X=rng.random((400,2)); base=np.array([t3.brute(x,y,120000)[0] for x,y in X]); print('---- mean',base.mean())
for h in (0,1/16384,1/8192,1/4096,1/2048,1/1024,1/256):
  for tJ,tX,l0,l1 in ((.03,.03,3,16),(.01,.01,3,16),(.01,.003,3,16),(.003,.003,3,16),(.003,.001,3,16)):
    t=time.time(); o=np.array([c3(x,y,h/2+1e-9,h/4+1e-9,tJ,tX,l0,l1) for x,y in X]); e=o[:,0]-base; print('h %.6f tJ %g tX %g l %d: loss %.4f min %.4f med %.4f max %.3f, evals %.0f jump %.1f smooth %.1f %.1fus'%(h,tJ,tX,l0,e.mean(),e.min(),np.median(e),e.max(),*o[:,1:].mean(0),(time.time()-t)/400*1e6),flush=True)
