"""ridge.py K fit.npz deficit.npz zdrop out.npz node [SX SG]: nonnegative x-dependent ridge at psi = 0 mod 60 degrees added to one node of a fit,
so that the merged cell dropping node zdrop (the node z = 2) meets the W limits: needed rise D(x) = max(0, L + SP - (P + eps)(t*)) / (1 - t*) at the node
on the left of zdrop (t* of zdrop in the merged cell; deficit.npz of deficit.py for the two end nodes of the merged cell, keys d<z>).
Ridge R = sum over the group of r(x) k(psi): r = K * g with K = s^2 >= 0 (s = sum over |q| <= 12 of a Gaussian weight, std SX in x), g >= 0 point weights;
k = (sum_{|m| <= 30} exp(-(m SG)^2 / 2) e^{i m psi})^2 normalized to k(0) = 1. Both factors are nonnegative trigonometric polynomials (|q| <= 24, m <= 60), so R >= 0."""
from polish import *
import scipy.signal as ss
def rot(x,k): c,s=np.cos(k*np.pi/3),np.sin(k*np.pi/3); return x@np.array([[c,-s],[s,c]]).T
if __name__=='__main__':
    K,fn,dfn,zd,out,node=sys.argv[1],sys.argv[2],sys.argv[3],float(sys.argv[4]),sys.argv[5],float(sys.argv[6]); SX=float(sys.argv[7]) if len(sys.argv)>7 else .025; SG=float(sys.argv[8]) if len(sys.argv)>8 else .05
    Z=dict(np.load(fn)); f=Fr(n=N,na=NA); D=np.load(dfn)
    if 'need' in D.files: z0,z1=float(D['z0']),float(D['z1']); t=(zd-z0)/(z1-z0); need=np.maximum(0,D['need'])
    else: ks=sorted(k for k in D.files if k.startswith('d')); z0,z1=[float(k[1:]) for k in ks]; t=(zd-z0)/(z1-z0); need=np.maximum(0,(1-t)*D[ks[0]]+t*D[ks[1]])/(1-t)
    assert abs(z0-node)<1e-9; X=D['X']; print('merged [%.7f, %.7f], t* %.4f: rise needed at %.7f up to %.3f, share > 0 %.4f, mean %.4f'%(z0,z1,t,node,need.max(),(need>0).mean(),need.mean()),flush=True)
    # s and K = s^2 in the (a, b) coordinates of the frequencies: q = (a/2, b/(2 S3)), a + b even
    A,B_=f.a,f.b; M_=int(abs(A).max()); Mb=int(abs(B_).max()); qn=np.hypot(A/2,B_/(2*S3)); w=np.where(f.N<=12*144+1e-6,np.exp(-(2*np.pi*qn*SX)**2/2),0.)
    Wg=np.zeros((2*M_+1,2*Mb+1)); Wg[A+M_,B_+Mb]=w; Kg=ss.fftconvolve(Wg,Wg[::-1,::-1]); Kh=Kg[A+2*M_,B_+2*Mb]; Kh[np.abs(Kh)<1e-12]=0; Kh/=Kh.sum()   # K(0) = 1
    q=f.q
    xt=X.reshape(-1,2); tt=need.reshape(-1)/2; s_=tt>0; xt,tt=xt[s_],tt[s_]; xs=np.r_[xt,xt*[1,-1]]   # r symmetric under y -> -y: G(x, 0) >= 2 r(x)
    Ex=np.exp(2j*np.pi*(xs@q.T)).astype(np.complex64); nt=len(xt); g=np.zeros(len(xs))
    gh=(np.conj(Ex).T@np.ones(len(xs),np.complex64)); cx=(Ex[:nt]@(Kh*gh).astype(np.complex64)).real; cx=np.r_[cx,cx]   # response to unit weights (overlap)
    for it in range(300):
        gh=(np.conj(Ex).T@g.astype(np.complex64)); r=(Ex[:nt]@(Kh*gh).astype(np.complex64)).real; sh=np.maximum(tt*1.02+.01-r,0)
        if it%25==0 or sh.max()<1e-3: print('  pass %d: shortfall max %.3f, weights %.2f'%(it,sh.max(),g.sum()),flush=True)
        if sh.max()<1e-3: break
        g+=np.r_[sh,sh]/cx
    gh=np.conj(Ex).T@g.astype(np.complex64); n=f.n; Rh=np.zeros((n,n),complex); np.add.at(Rh,(f.I%n,f.J%n),Kh*gh); rg_=(np.fft.ifft2(Rh)*n*n).real   # r at x = (i e1 + j e2)/n
    i,j=np.meshgrid(np.arange(n),np.arange(n),indexing='ij'); maps=[]
    for kk in range(6):
        for rf in (1,-1):
            ii,jj=(i+j,-j) if rf<0 else (i,j)
            for _ in range(kk): ii,jj=-jj,ii+jj
            maps.append((ii%n,jj%n,kk,rf))
    kc=np.exp(-(np.arange(-30,31)*SG)**2/2); kc/=kc.sum(); k2=np.convolve(kc,kc)   # k = (sum kc e^{i m psi})^2, coefficients m = -60..60, k(0) = 1
    kf=lambda ps: (np.exp(1j*np.outer(ps,np.arange(-60,61)))@k2).real
    gv=np.zeros((len(f.ps),n,n))
    for ii,jj,kk,rf in maps: gv+=kf(rf*f.ps+kk*np.pi/3)[:,None,None]*rg_[ii,jj][None]
    gv=gv.astype(np.float32); ar=f.adj(gv,(0.,0.))
    def G(p):
        v=np.zeros(len(p))
        for kk in range(6):
            for rf in (1,-1):
                x=p[:,:2]*[1,rf]; c,s2=np.cos(kk*np.pi/3),np.sin(kk*np.pi/3); y=x@np.array([[c,-s2],[s2,c]]).T; v+=(np.exp(2j*np.pi*(y@q.T))@(Kh*gh)).real*kf(rf*p[:,2]+kk*np.pi/3)
        return v
    rg=np.random.default_rng(3); tp=np.c_[rg.random((300,2))*[2,S3],rg.random(300)*np.pi/3]; tp[:100,2]=0; gt=G(tp); ga=f.at(ar,tp)
    print('ridge: mean %.5f; check at random points |adj - G| %.2e (G max %.3f); min of G on the grid %.2e'%(ar[f.r0,0].real,abs(gt-ga).max(),gv.max(),gv.min()),flush=True)
    j=int(abs(Z['z']-node).argmin()); a=Z['a'].copy(); a[j]=a[j]+ar; Z['a']=a; Z['Q']=Z['Q'].copy(); Z['Q'][j]=24; Z['M']=Z['M'].copy(); Z['M'][j]=60; np.savez(out,**Z); np.save(out.replace('.npz','-ridge.npy'),ar)
