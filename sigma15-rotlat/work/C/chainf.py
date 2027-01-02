"""chainf.py z0 dz K S Q M its n na shift single out.npz : as chain.py in float32 with a finer grid in psi; H from cell2 at a point (tiny cell) or with a margin"""
import sys; from lift3 import *; from fine import test
def chainf(z0,dz,K,S,Q,MM,its,n,na,sh,si,over=1.9,H=None,log=1):
    zs=[z0+dz*j/S for j in range(K*S+1)]; t0=time.time(); H=np.stack([grid(n,na,z,0,0,0,1440,si,0).astype(np.float32) for z in zs]) if H is None else H; mean=H.mean((1,2,3),dtype=float); print('grids %.0fs'%(time.time()-t0),mean.round(3),flush=True)
    x,y=qgrid(n); m=((np.hypot(x,y)<=Q)[:,:,None]&(np.arange(na//2+1)<=MM)[None,None]).astype(np.float32); ax=(0,1,2)
    w=np.zeros((len(zs),K+1)); 
    for j in range(len(zs)): k=min(j//S,K-1); t=j/S-k; w[j,k]+=1-t; w[j,k+1]+=t
    W0=w/w.sum(0); E=np.zeros_like(H); ov=over/(w@w.T).sum(0).max(); Pk=[0]*(K+1)
    for it in range(its):
        for k in range(K+1): Pk[k]=F.irfftn(F.rfftn(sum((np.float32(W0[j,k])*H[j]+np.float32(w[j,k])*E[j]) for j in range(len(zs)) if w[j,k])-np.float32(sh),axes=ax,workers=2)*m,s=H.shape[1:],axes=ax,workers=2)
        mx=0
        for j in range(len(zs)):
            D=H[j]-sum(np.float32(w[j,k])*Pk[k] for k in range(K+1) if w[j,k]); mx=max(mx,D.max())
            if it<its-1: E[j]=np.maximum(E[j]+np.float32(ov)*D,0)
        if log and it%50==49: print(it+1,'mean loss',(np.array([p.mean(dtype=float) for p in Pk])-mean[::S]).round(3),'max viol %.3f  %.0fs'%(mx,time.time()-t0),flush=True)
    return Pk,mean[::S],H
if __name__=='__main__':
    a=sys.argv; z0,dz,K,S,Q,MM,its,n,na,sh,si=float(a[1]),float(a[2]),int(a[3]),int(a[4]),float(a[5]),int(a[6]),int(a[7]),int(a[8]),int(a[9]),float(a[10]),int(a[11]); Pk,mean,H=chainf(z0,dz,K,S,Q,MM,its,n,na,sh,si); cs=[]
    for k in range(K+1): g,h,c,q=test(Pk[k],n,na,Q,MM,z0+k*dz,si); cs.append(c); print('node %d: loss %.3f, random points: violation mean %.4f, quantiles'%(k,Pk[k].mean(dtype=float)-mean[k],np.maximum(-g,0).mean()),np.quantile(g,[.001,.01,.05]).round(3),flush=True)
    np.savez(a[12],c=np.stack(cs).astype(np.complex64),q=q,z0=z0,dz=dz,MM=MM,Q=Q,mean=mean)
