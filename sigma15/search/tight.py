"""tight.py: loss of first-order cell bounds (radius d around every partner) per triangle, on the tightest triangles of the stress test"""
import lp; from lp import *
C=ctypes.CDLL(H+'/cnt.so'); setup.__globals__['lib']=C; L=setup(16384); q=np.load('q15.npz')['q'].reshape(-1,6).copy(); f4=np.float32; q[[i for i,v in enumerate(lp.LV) if v[0]!='hi']]=0
g=lambda a:P(np.ascontiguousarray(a,f4)); cD=np.maximum(q[:,3],0); cDN=np.maximum(2*q[:,3]+q[:,4],0); cN=np.minimum(q[:,3]+q[:,4]+q[:,5],0)
z=np.load('cert/stress5.npz'); T=z['C']; v=z['v']; rng=np.random.default_rng(0); T=T[rng.permutation(6000)[:1500]]; T=T[(T.min(1)>.3)&(T.max(1)<9)]; a,b,c=T.T; x=(a*a+b*b-c*c)/(2*a); X=np.zeros((len(T),3,2)); X[:,1,0]=a; X[:,2,0]=x; X[:,2,1]=np.sqrt(np.maximum(b*b-x*x,0)); X=np.ascontiguousarray(X)
print(len(T),'tight triangles, value: median %.2f max %.2f'%(np.median(v[:6000]),v.max()))
for d in (.0005,.001,.002,.004,.008):
    o=np.zeros((len(X),3)); C.cellloss(len(X),3,P(X),g(cD),g(cDN),g(cN),ctypes.c_float(d),P(o),ctypes.c_double(0),ctypes.c_double(99)); t=o.sum(1); print('d %.4f loss per triangle: median %.2f, 90%% %.2f, max %.2f | DD %.2f DN %.2f NN %.2f'%(d,np.median(t),np.quantile(t,.9),t.max(),*o.mean(0)),flush=True)
print('second-order remainder (both boundaries inside the cell)'); setup(65536)
for d in (.001,.002,.004,.008,.016,.03):
    o=np.zeros(len(X)); C.strips(len(X),P(X),g(cD),g(cDN),g(cN),ctypes.c_float(d),P(o)); print('d %.4f per triangle: median %.3f, 90%% %.3f, max %.2f'%(d,np.median(o),np.quantile(o,.9),o.max()),flush=True)
