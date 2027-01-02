from conv_ import *; import time
n=2000; X=tri(n,5); S,B=brute(X,20000); r=np.random.default_rng(1); u=r.random((n,2))*2-1; w=np.stack([(1-u[:,0])*(1-u[:,1]),(1+u[:,0])*(1-u[:,1]),(1-u[:,0])*(1+u[:,1]),(1+u[:,0])*(1+u[:,1])],1)/4
def go(which,h,tol,lmin,lmax):
    t=time.time(); o,st=box(X-u*[h,h/2],h,h/2,tol,lmin,lmax,which); dt=time.time()-t; e=(o*w).sum(1)-(B if which else S); a=X[:,0]>1/16
    print('SB'[which],'h1/%d tol %g lmin %d lmax %d: loss mean %.4f (x1>1/16 %.4f) max %.4f min %.5f ; intervals %.0f, us/box %.1f'%(1/h,tol,lmin,lmax,e.mean(),e[a].mean(),e.max(),e.min(),st[0]/n,dt*2/n*1e6),'ls',np.round(st[1:9]/n,4),'ac',np.round(st[9:]/n,1),flush=True)
for h in (1/1024,1/2048,1/4096): 
    for tol,lx in ((1e-3,8),(3e-4,9),(1e-4,10)): go(1,h,tol,3,lx)
for lmin in (0,2,3):
    for lmax in (9,11,13): go(0,1/8192,1e-3,lmin,lmax)
