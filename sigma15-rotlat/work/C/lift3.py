"""lift3.py z Q M its h [n nt single]: loss of the 3D majorant when P - variation of P over the cell >= upper bound of H over the cell of half widths h (X box), h (w box)"""
import sys,time; from loss1 import *; import scipy.fft as F; W=2
def hpt(p,single=0): # value at points with cell2
    from loss2 import L2,P,d; p=np.ascontiguousarray(p); o=np.zeros((len(p),8)); L2.hcell(len(p),P(p),d(1e-9),d(1e-9),d(1e-9),d(.01),int(single),P(o)); r=np.zeros((len(p),4)); r[:,0]=o[:,0]; r[:,1:]=o[:,5:]; return r
def qgrid(n): f=np.fft.fftfreq(n,1/n); I,J=np.meshgrid(f,f,indexing='ij'); return I/2,(J-I/2)/3**.5
def grid(n,na,z,hx,hr,ht,nt,single,bv=1):
    # X=(2i/n+j/n, s3 j/n), psi=2pi(k+.5)/na ; reduce by rotation (60 deg) and the reflection and the swap is not used here: k in one sixth only, then rotate back
    k=np.arange(na//6); i,j,kk=np.meshgrid(np.arange(n),np.arange(n),k,indexing='ij'); p=np.stack([2*i/n+j/n,3**.5*j/n,2*np.pi*(kk+.5)/na,0*i+z],-1).reshape(-1,4).astype(float)
    # reflection psi -> pi/3 - psi : half of them
    zz=(i==0)&(j==0)&(hx==0); p[zz.reshape(-1),0]+=1e-5*np.cos(.3); p[zz.reshape(-1),1]+=1e-5*np.sin(.3)   # H jumps at X = 0
    half=(kk<(na//6+1)//2).reshape(-1); o=np.zeros(len(p)); r=hp(p[half],nt,hx,hr,ht,bv) if hx else hpt(p[half],single); o[half]=r[:,1] if single else r[:,0]; o=o.reshape(n,n,na//6)
    # reflection in the line of angle 30 deg: lattice coordinates (i,j): a1=(2,0)->(1,s3)=a2 : swaps i and j
    q=np.arange((na//6+1)//2,na//6); o[:,:,q]=np.transpose(o[:,:,na//6-1-q],(1,0,2))
    H=np.zeros((n,n,na)); I,J=np.meshgrid(np.arange(n),np.arange(n),indexing='ij'); i1,j1=I,J
    for s in range(6):
        H[i1%n,j1%n,s*(na//6):(s+1)*(na//6)]=o   # rotation by 60: (i,j)->(-j,i+j)
        i1,j1=-j1,i1+j1
    return H
def lift(H,Q,MM,h=0,z=1,its=300,over=1.9,V0=None):
    n=H.shape[0]; na=H.shape[2]; x,y=qgrid(n); m=(np.hypot(x,y)<=Q)[:,:,None]&(np.arange(na//2+1)<=MM)[None,None]; ax=(0,1,2); mean=H.mean()
    fr=[(2j*np.pi*x)[:,:,None],(2j*np.pi*y)[:,:,None],(1j/z*np.arange(na//2+1))[None,None]]
    V=0*H if V0 is None else V0; e=0*H
    for k in range(its):
        Ph=F.rfftn(H+V+e,axes=ax,workers=W)*m; P=F.irfftn(Ph,s=H.shape,axes=ax,workers=W)
        if h>0 and (k%10==0 or k>=its-3): V=h*sum(abs(F.irfftn(Ph*f,s=H.shape,axes=ax,workers=W)) for f in fr)
        d=H+V-P
        if k<its-1: e=np.maximum(e+over*d,0)
    return P+max(d.max(),0),P.mean()+max(d.max(),0)-mean,d.max(),V
if __name__=='__main__':
    z,Q,MM,its,h=float(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),float(sys.argv[5]); n=int(sys.argv[6]) if len(sys.argv)>6 else 120; nt=int(sys.argv[7]) if len(sys.argv)>7 else 1440; single=len(sys.argv)>8 and sys.argv[8]=='1'; na=180 if MM<=60 else 6*((3*MM+5)//6)
    t=time.time(); H=grid(n,na,z,0,0,0,nt,single,0); print('grid %.0fs mean %.3f max %.3f'%(time.time()-t,H.mean(),H.max()),flush=True)
    P,l,u,V=lift(H,Q,MM,0,z,its); print('z %.3f Q %g M %d h 0: loss %.3f (last lift %.3f) %.0fs'%(z,Q,MM,l,u,time.time()-t),flush=True)
    for hh in [h] if h>0 else (.0005,.001,.002): Hp=grid(n,na,z,hh,hh,hh,nt,single); P,l2,u,V=lift(Hp,Q,MM,hh,z,its); print('  h %.4f: mean H+ - H %.3f, mean V %.3f, total loss over the mean of H %.3f (last lift %.3f) %.0fs'%(hh,(Hp-H).mean(),V.mean(),P.mean()-H.mean(),u,time.time()-t),flush=True)
