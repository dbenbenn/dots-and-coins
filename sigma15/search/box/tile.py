import numpy as np,ctypes,sys,time
C=ctypes.CDLL('./box/tile.so'); P=lambda a:a.ctypes.data_as(ctypes.c_void_p)
q=np.load('q15.npz')['q'].reshape(-1,6)[-12:]; cD=np.maximum(q[:,3],0); cDN=np.maximum(2*q[:,3]+q[:,4],0); cN=np.minimum(q[:,3]+q[:,4]+q[:,5],0)
print('coefficients of DD, DN, NN per level'); print(np.stack([cD,cDN,cN]).round(4)); print('signs as assumed:',np.allclose(cD,q[:,3]),np.allclose(cDN,2*q[:,3]+q[:,4]),np.allclose(cN,q[:,3]+q[:,4]+q[:,5]))
z=np.load('cert/stress5.npz'); T=z['C'][np.random.default_rng(0).permutation(6000)[:600]]; T=T[(T.min(1)>.3)&(T.max(1)<9)][:96]; a,b,c=T.T; x=(a*a+b*b-c*c)/(2*a); X=np.zeros((len(T),3,2)); X[:,1,0]=a; X[:,2,0]=x; X[:,2,1]=np.sqrt(np.maximum(b*b-x*x,0)); X=np.ascontiguousarray(X)
print(len(X),'tight triangles: loss per triangle, minimum / product of roots')
for nu,na,ns in [(32,1024,1),(64,1024,1),(64,2048,1),(64,2048,2),(64,2048,4),(128,2048,1),(128,4096,1),(128,4096,4)]:
    t=time.time(); o=np.zeros((len(X),2)); C.tiles(len(X),P(X),nu,na,ns,12,P(np.ascontiguousarray(cD,float)),P(np.ascontiguousarray(cDN,float)),P(np.ascontiguousarray(cN,float)),P(o)); print('u bins %d rotation cells %d sub-bands %d: median %.3f / %.3f, 90%% %.3f / %.3f, max %.3f / %.3f  (%.0fs)'%(nu,na,ns,*np.median(o,0),*np.quantile(o,.9,0),*o.max(0),time.time()-t),flush=True)
