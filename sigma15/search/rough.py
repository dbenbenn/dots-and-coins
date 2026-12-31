"""rough.py: how rough is the pair term?  Error of interpolation (hat functions with spacing h in both distances, MT cosine modes) at random points, by range of distances"""
import lp; from lp import *
C2=ctypes.CDLL(H+'/cnt.so'); setup.__globals__['lib']=C2; S=16384; L=setup(S); q=np.load('q15.npz')['q'].reshape(-1,6).copy(); q[[i for i,v in enumerate(lp.LV) if v[0]!='hi']]=0; qf=np.ascontiguousarray(q,np.float32)
def pv(R): R=np.ascontiguousarray(R,float); o=np.zeros(len(R)); C2.pairval(len(R),P(R),P(qf),P(o)); return -o
rng=np.random.default_rng(0); N=60; NT=720; th=np.arange(NT+1)/NT*np.pi
def prof(r,s):   # profiles over theta
    m=len(r); return pv(np.stack([np.repeat(r,NT+1),np.repeat(s,NT+1),np.tile(th,m)],1)).reshape(m,NT+1)
w=np.r_[.5,np.ones(NT-1),.5]
def cut(V,MT,fej=True):
    m=np.arange(MT); Cs=np.cos(np.outer(th,m)); c=(V*w)@Cs*2/NT; c[:,0]/=2
    if fej: c=c*(1-(m/MT)**2)
    return c@Cs.T
print('range of r,s | rms of the term about its mean over theta | per h: rms, 99.9 %, max error of the interpolation in r,s | per MT: same for the cut in the angle')
for lo,hi in ((.1,.5),(.5,1.5),(1.5,2.5),(2.5,4),(4,6),(6,10),(10,20)):
    r=rng.uniform(lo,hi,N); s=np.where(rng.random(N)<.5,rng.uniform(lo,hi,N),rng.uniform(.3,hi,N)); V=prof(r,s); f=lambda e:'%.2f/%.1f/%.1f'%(e.std(),np.quantile(e,.999),e.max())
    o='[%g,%g] rms %.2f |'%(lo,hi,(V-V.mean(1,keepdims=True)).std())
    for h in (.2,.1,.05,.02,.01):
        a=np.floor(r/h)*h; b=np.floor(s/h)*h; x=(r-a)/h; y=(s-b)/h; g=lambda z:np.maximum(z,1e-3); I=0
        for u,wu in ((a,1-x),(a+h,x)):
            for v,wv in ((b,1-y),(b+h,y)): I=I+(wu*wv)[:,None]*prof(g(u),g(v))
        o+=' h=%g %s'%(h,f(V-I))
    for MT in (32,64,128,256): o+=' MT=%d %s'%(MT,f(V-cut(V,MT)))
    print(o,flush=True)
