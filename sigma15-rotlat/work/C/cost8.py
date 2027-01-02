"""cost8.py c.npz single look weight tol n hx eps z0 z1: cost of the check with cell8 on n random base cells of the z cell [z0,z1] (inside the interpolation interval of c.npz)"""
import sys,time,os; from viol import P_at; from lift3 import *; from adapt2 import SerC; L=C.CDLL(H+'/libadapt8.so'); L.setK2(P(K)); f_=C.c_double; L.setW(f_(float(os.environ.get('PW','.5'))))
def cost(S,single,look,wg,tol,n,hx,eps,z0,z1,seed=3,maxd=18,rep=1):
    rng=np.random.default_rng(seed); cen=np.stack([2*rng.random(n),3**.5*rng.random(n),2*np.pi*rng.random(n)],1); ha=hx/z1; pol=S.local(cen,hx,ha,5); t0,t1=(z0-S.z0)/S.dz,(z1-S.z0)/S.dz; q=pol.reshape(n,-1,2); a=q[:,:,0]*(1-t0)+q[:,:,1]*t0; b=q[:,:,0]*(1-t1)+q[:,:,1]*t1; pol=np.stack([a,b],2)
    N=3000; u=rng.random((N,4))*[2,2,2,1]-[1,1,1,0]; mon=np.einsum('ni,nj,nk->nijk',*[u[:,k][:,None]**np.arange(6) for k in range(3)]).reshape(N,-1); raise_=np.zeros(n)
    for i in range(n): v=mon@pol[i]; v=v[:,0]*(1-u[:,3])+v[:,1]*u[:,3]; p=np.stack([cen[i,0]+hx*u[:,0],cen[i,1]+hx*u[:,1],cen[i,2]+ha*u[:,2],z0+(z1-z0)*u[:,3]],1); h=hpt(p,single); raise_[i]=max(0,((h[:,1] if single else h[:,0])-v).max()); pol[i,0]+=raise_[i]
    pol=np.ascontiguousarray(pol.reshape(n,-1)); o=np.zeros((n,4)); lev=np.zeros(64); t=time.time(); L.adapt8(n,P(cen),P(pol),5,f_(z0),f_(z1-z0),f_(hx),f_(ha),f_(eps),single,maxd,look,f_(wg),f_(tol),P(o),P(lev)); t=time.time()-t; base=2*3**.5*2*np.pi/((2*hx)**2*2*ha)/12; nb=o[:,2].mean()
    if rep: print('z [%.5f, %.5f] eps %.2f hx %.3f look %d wg %.1f: nodes %.1f max %.0f evals %.1f, us/eval %.1f, failing %.3f vol %.1e; base cells %.2e, evals in all %.2e, thread h %.2f; raise mean %.4f max %.3f'%(z0,z1,eps,hx,look,wg,o[:,0].mean(),o[:,0].max(),nb,2e6*t/o[:,2].sum(),(o[:,1]>0).mean(),o[:,3].mean(),base,base*nb,base*2*t/n/3600,raise_.mean(),raise_.max()),flush=True)
    if os.environ.get('WORST'):
        S3=3**.5
        def dl(u): b=round(u[1]/S3) ; return min(np.hypot(u[0]-2*i-j,u[1]-S3*j) for j in range(int(b)-1,int(b)+2) for i in range(-3,4))
        for k in np.argsort(-o[:,0])[:8]: x,y,A=cen[k]; w=z0*np.array([np.cos(A),np.sin(A)]); X=np.array([x,y]); print('   nodes %d failed %d: x %.4f y %.4f psi %.4f; dist to lattice X %.3f Y %.3f w %.3f'%(o[k,0],o[k,1],x,y,A,dl(X),dl(X-w),dl(w)))
    return o,cen,raise_
if __name__=='__main__': a=sys.argv; S=SerC(a[1]); cost(S,int(a[2]),int(a[3]),float(a[4]),float(a[5]),int(a[6]),float(a[7]),float(a[8]),float(a[9]),float(a[10]))
