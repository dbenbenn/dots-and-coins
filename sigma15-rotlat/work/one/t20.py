from conv_ import *; import time
n=600; X=tri(n); S,B=brute(X,20000)
for h in (1/1024,1/2048,1/4096,1/8192):
  for tol in (1e-3,3e-4):
    r=np.random.default_rng(1); u=r.random((n,2))*2-1; C0=X-u*[h,h/2]
    t=time.time(); o,st=box(C0,h,h/2,tol,3,12,0); dt=time.time()-t; w=np.stack([(1-u[:,0])*(1-u[:,1]),(1+u[:,0])*(1-u[:,1]),(1-u[:,0])*(1+u[:,1]),(1+u[:,0])*(1+u[:,1])],1)/4; v=(o*w).sum(1); e=v-S
    print('S h1/%d tol %g: loss mean %.4f max %.4f min %.5f ; intervals %.0f, us/box %.1f'%(1/h,tol,e.mean(),e.max(),e.min(),st[0]/n,dt*2/n*1e6),'ls',np.round(st[1:9]/n,4),'ac',np.round(st[9:]/n,1))
for h in (1/1024,1/2048,1/4096):
  for tol in (1e-3,3e-4):
    C0=X-u*[h,h/2]; t=time.time(); o,st=box(C0,h,h/2,tol,3,10,1); dt=time.time()-t; v=(o*w).sum(1); e=v-B
    print('B h1/%d tol %g: loss mean %.4f max %.4f min %.5f ; intervals %.0f, us/box %.1f'%(1/h,tol,e.mean(),e.max(),e.min(),st[0]/n,dt*2/n*1e6),'ls',np.round(st[1:9]/n,4),'ac',np.round(st[9:]/n,1))
