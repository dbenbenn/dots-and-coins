"""D part of the tile loss with the family a^t (1-a)^(1-t) (same t for both partners), equal distances, against the angle; and the mean over all angles"""
import sys; sys.path.insert(0,'box'); import numpy as np,ctypes; from fastv import D_,P,q12
cD=q12[:,3]; cDN=2*q12[:,3]+q12[:,4]; R=np.ascontiguousarray([.01,.1,.5,1.,2.02,3.,6.03,8.95,20.]); nr=len(R); TH=np.array([0,.0031,.0062,.0123,.0245,.049,.098,.2]); cor=lambda x,y:np.fft.irfft(np.fft.rfft(x)*np.conj(np.fft.rfft(y)))/x.shape[-1]
for nu,na,ns in ((16,1024,1),(16,1024,4),(16,2048,1),(32,4096,1)):
    lag=np.round(TH/(2*np.pi/na)).astype(int); nb=12*ns; buf=np.zeros((nr,nb+1,na),np.float32); res={}
    for b in range(nu):
        u0,u1=np.pi/6*b/nu,np.pi/6*(b+1)/nu; hx=1/np.cos((u0+u1)/2)**2; D_.digits(nr,P(R),ctypes.c_double(u0),ctypes.c_double(u1),na,nb,ctypes.c_double(1/36/ns),4,P(buf)); N=buf[:,1:].astype(float); D=np.maximum(buf[:,:1]-N,0); W=np.array([np.pi*np.clip((hx-1-l/36/ns)*36*ns,0,1)/36/ns*1e4/nu for l in range(nb)]); l=np.arange(nb)//ns; L=l<3
        def x(a,t): m=(a>1e-6)&(a<1-1e-6); return np.where(m,np.clip(a,1e-9,1)**t*np.clip(1-a,1e-9,1)**(1-t),0)
        for tD,tN in ((.5,.5),(.75,.75),(1,1)):
            xD,yD,yN=x(D[:,L],tD),x(D[:,L],tN),x(N[:,L],tN); c1=cor(xD,xD); c2=cor(yD,yN); f=lambda z,c:np.einsum('rlt,l->rt',z,(W*c[l])[L]); z=np.stack([f(c1[...,lag],2*cD),2*f(c2[...,lag],cDN)]); mm=np.stack([f(c1.mean(2)[...,None],2*cD),2*f(c2.mean(2)[...,None],cDN)]); res[tD]=res.get(tD,0)+np.concatenate([z,mm],2)
    print('bins %d cells %d bands x%d: DD+DN at angles'%(nu,na,ns),TH,'| mean')
    for i,r in enumerate(R): print('  r %5.2f '%r+'   '.join('t %.2f: %s | %.2f'%(t,v.sum(0)[i,:-1].round(2),v.sum(0)[i,-1]) for t,v in res.items()))
