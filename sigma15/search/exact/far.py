"""far.py : G of the hybrid inequality (products only within R0) on hard sets and on families of spread-out sets, per R0"""
import sys; sys.path[:0]=['box','.']; import numpy as np,ctypes,itertools; L_=ctypes.CDLL('./exact/farlib.so'); P=lambda a:a.ctypes.data_as(ctypes.c_void_p); f4=np.float32; n=15; S3=3**.5; rng=np.random.default_rng(0)
q=np.load('q15.npz')['q'].reshape(-1,6)[-12:].astype(f4); S=16384; i=np.arange(S); A=(2*np.pi*(i+.5)/S).astype(f4); U=((2*((i*.6180339887498949)%1)-1)*np.pi/6).astype(f4); SH=1+np.arange(12)/36+1/72; W=np.array([np.pi*np.clip((1/np.cos(U.astype(float))**2-(s-1/72))*36,0,1)/36 for s in SH],f4); T=(SH**-.5).astype(f4)
RR=np.array([4.1,6.1,8,10,12,14,20,99],f4); c0=(n*np.pi-(n-1)*2*S3)*1e4
def G(X,q=q): X=np.ascontiguousarray(X,float); o=np.zeros((len(X),len(RR))); L_.farval(len(X),n,P(X),S,P(A),P(U),12,P(T),P(np.ascontiguousarray(W)),P(np.ascontiguousarray(q,f4)),len(RR),P(RR),P(o)); return c0+o
if __name__=='__main__':
    np.set_printoptions(precision=3,suppress=True,linewidth=170); print(q); print('q(1,0)',q[:,0]+q[:,1]+q[:,3],'q(1,1)',q.sum(1))
    P0=np.concatenate([np.load(f)['X'][:k] for f,k in (('q15.npz',400),('run_u15.npz',300),('run_w15_3.npz',300))]); F={'hard sets':P0}
    lat=np.array([(2*i+j,S3*j) for i in range(-30,31) for j in range(-30,31)],float); r=np.hypot(*lat.T); nb=lat[(r<4.01)&(r>.1)]; east=nb[nb[:,0]>.5]
    F['lines']=np.array([[(h*i,0) for i in range(15)] for h in (.5,1,1.5,2,2.5,3,3.4641,3.7,3.99)])
    def walk(st,k,rand=False):
        p=[np.zeros(2)]
        for _ in range(14): o=p[rng.integers(len(p))] if rng.random()<k else p[-1]; t=rng.uniform(-.6,.6); l=rng.uniform(.3,4); p.append(o+(np.array([l*np.cos(t),l*np.sin(t)]) if rand else st[rng.integers(len(st))]))
        return np.array(p)
    F['lattice walks']=np.array([walk(nb,.3) for _ in range(300)]); F['stretched lattice walks']=np.array([walk(east,.2) for _ in range(300)]); F['stretched random walks']=np.array([walk(None,.2,True) for _ in range(300)])
    def dumb():          # two or three tight or lattice clumps joined by a chain of steps <= 4
        c=[np.zeros(2)]; k=rng.integers(1,6)
        for _ in range(k): t=rng.uniform(-.5,.5); c.append(c[-1]+rng.uniform(2,4)*np.array([np.cos(t),np.sin(t)]))
        c=np.array(c); m=n-len(c); e=np.where(rng.random(m)<.5,0,len(c)-1); small=lat[r<3.6]; off=small[rng.integers(len(small),size=m)] if rng.random()<.5 else rng.normal(0,1,(m,2))*np.exp(rng.uniform(-5,.5)); return np.r_[c,c[e]+off+rng.normal(0,1e-3,(m,2))]
    F['two clumps and a chain']=np.array([dumb() for _ in range(600)]); print('R0:                      ',RR)
    for k,X in F.items(): v=G(X); print('%-26s'%k,'least G',v.min(0).round(0))
