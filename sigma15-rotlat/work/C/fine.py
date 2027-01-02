"""fine.py z Q M its n na shift single: loss of the majorant at a single z on finer grids, and the violation at random points"""
import sys; from lift3 import *
def test(P0,n,na,Q,MM,z,single,N=20000):   # P0 values on the grid -> (gap at random points)
    m=np.arange(MM+1); c=np.fft.rfft(P0.astype(np.float32),axis=2)[:,:,:MM+1]; c=np.fft.fft2(c,axes=(0,1))/(n*n*na); x,y=qgrid(n); s=np.hypot(x,y)<=Q+1e-9; c=c[s]*np.exp(-1j*m*np.pi/na)*np.where(m>0,2,1); q=np.stack([x[s],y[s]],1)
    r=np.random.default_rng(5); p=np.stack([2*r.random(N),3**.5*r.random(N),2*np.pi*r.random(N),np.full(N,z)],1); v=np.zeros(N)
    for b in np.array_split(np.arange(N),N//2000): X=np.exp(2j*np.pi*(p[b,:2]@q.T)); v[b]=np.einsum('iq,iq->i',X,np.exp(1j*np.outer(p[b,2],m))@c.T).real
    h=hp(p,2880)[:,1 if single else 0]; return v-h,h,c,q
if __name__=='__main__':
    a=sys.argv; z,Q,MM,its,n,na,sh,si=float(a[1]),float(a[2]),int(a[3]),int(a[4]),int(a[5]),int(a[6]),float(a[7]),int(a[8]); t=time.time(); H=grid(n,na,z,0,0,0,1440,si,0).astype(np.float32); print('grid %.0fs mean %.3f'%(time.time()-t,H.mean()),flush=True)
    x,y=qgrid(n); m=((np.hypot(x,y)<=Q)[:,:,None]&(np.arange(na//2+1)<=MM)[None,None]).astype(np.float32); ax=(0,1,2); e=0*H; mean=H.mean(dtype=float)
    for k in range(its):
        Pp=F.irfftn(F.rfftn(H-sh+e,axes=ax,workers=2)*m,s=H.shape,axes=ax,workers=2); d=H-Pp
        if k%50==49 or k==its-1:
            print('  %d mean loss %.3f max viol %.3f  %.0fs'%(k+1,Pp.mean(dtype=float)-mean,d.max(),time.time()-t),flush=True)
        if k<its-1: e=np.maximum(e+1.9*d,0)
    g,h,c,q=test(Pp,n,na,Q,MM,z,si); print('z %.3f Q %g M %d n %d na %d: loss %.3f; at random points: violation mean %.4f, quantiles .001 .01 .05'%(z,Q,MM,n,na,Pp.mean(dtype=float)-mean,np.maximum(-g,0).mean()),np.quantile(g,[.001,.01,.05]).round(3),'%.0fs'%(time.time()-t),flush=True)
    if len(a)>9: np.savez(a[9],c=c.astype(np.complex64),q=q,z=z,loss=Pp.mean(dtype=float)-mean)
