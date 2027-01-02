"""jm.py c.npz [single] [RM]: sup over r>=56, phi of J (or of S'+corner) minus the limit for the series of chainf.py, node by node; S' majorant |q|<=40 (cached)"""
import sys,os; from lift3 import *; from adapt2 import SerC; from scipy.special import jv
def J0(x): return np.sqrt(2/np.pi/x)*(np.cos(x-np.pi/4)*(1-9/128/x**2)+np.sin(x-np.pi/4)/8/x)
def smaj():
    f=H+'/smaj.npz'
    if not os.path.exists(f):
        sys.path.insert(0,H+'/..'); from tor_ import Tor; import maj3; n=240; s=Tor(n,1440).one(); m=maj3.mask2(n,40)[:,:n//2+1]; P_,l,u=maj3.lift(s,m,1500); c=np.fft.fft2(P_).real/n/n; x,y=maj3.qgrid(n); N=np.round(12*(x*x+y*y)).astype(int); sel=(N>0)&(N<=12*1600); sh=np.unique(N[sel]); cs=np.bincount(np.searchsorted(sh,N[sel]),c[sel],len(sh)); np.savez(f,sh=sh,cs=cs,c0=c[0,0],lim=s.mean())
    Z=np.load(f); return Z['sh'],Z['cs'],float(Z['c0']),float(Z['lim'])
def series(c,q):  # c[q,m] with P=Re sum c e(qX) e(i m psi) -> shells N, coefficients (m,shell) of J_m(wn r) cos(m phi)
    N=np.round(12*(q**2).sum(1)).astype(int); th=np.arctan2(q[:,1],q[:,0]); M=c.shape[1]; m=np.arange(M); a=(c*np.exp(1j*np.outer(th,m))*(1j)**m).real; sel=N>0; sh=np.unique(N[sel]); idx=np.searchsorted(sh,N[sel]); return sh,np.stack([np.bincount(idx,a[sel,k],len(sh)) for k in range(M)]),c[N==0,0].real.sum()
def sup(c,q,z,single,RM=120,dr=.02):
    sh0,cs,c0,lim=smaj(); k0=2*np.pi*np.sqrt(sh0/12); rf=np.arange(55.9,RM+z+1,.004); Sf=c0+np.concatenate([J0(np.outer(b,k0)).dot(cs) for b in np.array_split(rf,200)])
    sh,A,a0=series(c,q); k=2*np.pi*np.sqrt(sh/12); MM=len(A)-1; ph=np.linspace(0,np.pi,241); E=np.cos(np.outer(np.arange(MM+1),ph)); best=[]
    for r in np.array_split(np.arange(56,RM,dr),max(1,int((RM-56)/2))):
        X=np.outer(r,k); a=J0(X); b=jv(1,X); G=np.zeros((len(r),MM+1))
        for m in range(MM+1): G[:,m]=a.dot(A[m]); a,b=b,2*(m+1)/X*b-a
        Pj=G@E+a0; tot=Pj+np.interp(r,rf,Sf)[:,None]
        if not single: r2=np.sqrt(r[:,None]**2+z*z-2*r[:,None]*z*np.cos(ph)); tot=tot+np.interp(r2,rf,Sf); tot[r2<56]=-99
        i=np.unravel_index(tot.argmax(),tot.shape); best.append((tot[i],r[i[0]],ph[i[1]],Pj.max()))
    b=np.array(best); i=b[:,0].argmax(); return b[i,0]-(1 if single else 2)*lim,b[i,1],b[i,2],b[:,3].max(),a0,abs(A).sum()
if __name__=='__main__':
    S=SerC(sys.argv[1]); si=int(sys.argv[2]) if len(sys.argv)>2 else 0; RM=float(sys.argv[3]) if len(sys.argv)>3 else 90
    for k in range(len(S.c)): z=S.z0+k*S.dz; t=time.time(); j=sup(S.c[k],S.q,z,si,RM); print('z %.4f: sup J - limit %.3f at r %.2f phi %.3f; sup of the pairs - limit %.3f; loss of the mean %.3f; sum|c| %.0f  %.0fs'%(z,j[0]-S.mean[k],j[1],j[2],j[3]-S.mean[k],j[4]-S.mean[k],j[5],time.time()-t),flush=True)
