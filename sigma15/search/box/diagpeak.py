"""tile loss at equal distances against the angle, for several tile sizes; split in the D part (DD, DN) and the NN part; and the excess of the one-distance bound for NN: |2cN| (N(r)+N(s))/2 - true"""
import sys; sys.path.insert(0,'box'); import numpy as np,ctypes; from fastv import D_,P,q12
cD=q12[:,3]; cDN=2*q12[:,3]+q12[:,4]; cN=-(q12[:,3]+q12[:,4]+q12[:,5]); R=np.ascontiguousarray([.5,1.,3.,6.03,8.95,20.]); nr=len(R); TH=np.array([0,.0031,.0062,.0123,.0245,.049,.098,.2]); cor=lambda x,y:np.fft.irfft(np.fft.rfft(x)*np.conj(np.fft.rfft(y)))/x.shape[-1]
for nu,na,ns in ((16,2048,1),(32,4096,1),(32,4096,2),(48,4096,2),(64,8192,2)):
    lag=np.round(TH/(2*np.pi/na)).astype(int); A=np.zeros((nr,3,len(TH))); nb=12*ns; buf=np.zeros((nr,nb+1,na),np.float32)
    for b in range(nu):
        u0,u1=np.pi/6*b/nu,np.pi/6*(b+1)/nu; hx=1/np.cos((u0+u1)/2)**2; D_.digits(nr,P(R),ctypes.c_double(u0),ctypes.c_double(u1),na,nb,ctypes.c_double(1/36/ns),4,P(buf)); N=buf[:,1:].astype(float); D=np.maximum(buf[:,:1]-N,0); w=lambda a:np.sqrt(np.maximum(a*(1-a),0)); W=np.array([np.pi*np.clip((hx-1-l/36/ns)*36*ns,0,1)/36/ns*1e4/nu for l in range(nb)]); l=np.arange(nb)//ns
        A[:,0]+=np.einsum('rlt,l->rt',(cor(w(D),w(D))*(2*cD[l])[:,None]+2*cor(w(D),w(N))*cDN[l][:,None])[...,lag],W); A[:,1]+=np.einsum('rlt,l->rt',cor(w(N),w(N))[...,lag],W*2*cN[l]); A[:,2]+=np.einsum('rlt,l->rt',(N.mean(2)[...,None]-cor(N,N)[...,lag]),W*2*cN[l])
    print('bins %d cells %d bands x%d; angles'%(nu,na,ns),TH)
    for i,r in enumerate(R): print('   r %.2f: D part'%r,A[i,0].round(2),' NN tiles',A[i,1].round(2),' NN one-distance',A[i,2].round(2))
