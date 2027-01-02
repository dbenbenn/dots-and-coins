"""final3.py fit.npz out.npz [h U z...]: the final J3 fit: nodes of fit.npz without z = 2 (merged cell [1.99998, 2.0005]), optional x-independent ridge h k(psi)
(ridge2.py) at the nodes z..., allowed per node = the smaller allowance of its (merged) adjacent cells."""
from ridge2 import *
if __name__=='__main__':
    fn,out=sys.argv[1:3]; Z=dict(np.load(fn)); f=Fr(n=N,na=NA); keep=np.abs(Z['z']-2)>1e-9; a=Z['a'][keep].copy(); z=Z['z'][keep]; Q=Z['Q'][keep].copy(); M=Z['M'][keep].copy()
    run=runs('J',float(z[0]),float(z[-1]))[0]; i=[k for k,c in enumerate(run) if abs(c[1]-2)<1e-9][0]; run=run[:i]+[[run[i][0],run[i+1][1],min(run[i][2],run[i+1][2])]]+run[i+2:]
    nd=np.array(zz(run)[0]); assert np.abs(nd-z).max()<1e-6; al=np.array(allowed(run))
    if len(sys.argv)>3:
        h,U=float(sys.argv[3]),float(sys.argv[4]); c=kco(U); kf=lambda ps: (np.cos(np.outer(6*ps,np.arange(6)))@c)**2
        ar=f.adj(np.ascontiguousarray(np.broadcast_to(h*kf(f.ps)[:,None,None],(len(f.ps),f.n,f.n)).astype(np.float32)),(0.,0.))
        for x in sys.argv[5:]: j=int(np.abs(z-float(x)).argmin()); assert abs(z[j]-float(x))<1e-6; a[j]+=ar; Q[j]=24; M[j]=60
        print('ridge h %.2f U %.3f mean %.4f at %s'%(h,U,ar[f.r0,0].real,sys.argv[5:]))
    kk=Z['p'][:,3].astype(int); print('nodes',len(z),'allowed',al.round(3))
    np.savez(out,a=a,z=z,mean=Z['mean'][keep],allowed=al,left=Z['left'][keep],p=np.zeros((0,5)),g=np.zeros(0),Q=Q,M=M)
