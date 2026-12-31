import numpy as np,re
s=open('/tmp/sigma15-native/gen/Ev2.t').read(); K=np.array(eval(re.search(r'KtA .*?:= (.*)',s).group(1).replace('#[','[')),float); print(K.shape,'\n',K.astype(int))
P=[(2*i+j,j*3**.5) for i in range(-2,3) for j in range(-2,3)]; P=[p for p in P if p!=(0,0) and p[0]**2+p[1]**2<16]
rg=np.random.default_rng(1); M=60000; 
# points of the sector 0..pi/6 outside the unit circle inside the hexagon x<1
u=[];
x=rg.uniform(0,1,8*M*4); y=rg.uniform(0,.578,8*M*4); q=(x*x+y*y>=1)&(y<=x/3**.5); x,y=x[q],y[q]; n=len(x); A=.0268*0+ (1/(2*3**.5)-np.pi/12); print(n,'area of the sector',A)
b=np.minimum(((x*x+y*y-1)*36).astype(int),11); Q=np.hypot(x,y)
T=2048; th=(np.arange(T)+.5)*2*np.pi/T; c,sn=np.cos(th),np.sin(th)
def ind(x,y,q2,r):          # own disc and neighbors
    o=(x[:,None]*c+y[:,None]*sn<-r/2); 
    for p in P:
        d=(x-p[0])**2+(y-p[1])**2-q2; m=d<2*r*2.3+1e-12
        if m.any(): o[m]|=d[m,None]+2*r*((x[m]-p[0])[:,None]*c+(y[m]-p[1])[:,None]*sn)+r*r<0
    return o
def ch(r0,r1):
    R=np.zeros((12,2))
    for a in range(0,min(n,40000),2000):
        s=slice(a,a+2000); X,Y,q=x[s],y[s],Q[s]; N0,N1=(ind(X,Y,q*q,r) for r in (r0,r1)); U0,U1=(ind(X/q,Y/q,np.ones(len(X)),r) for r in (r0,r1)); D0,D1=U0&~N0,U1&~N1
        dN=(N0!=N1).mean(1); dD=((U0.astype(int)-N0)!=(U1.astype(int)-N1)).mean(1)
        np.add.at(R[:,0],b[s],dD); np.add.at(R[:,1],b[s],dN)
    return R/40000*A*12
k=10000*3**.5; kd=2**20
for kd in (2**20,): 
    for r in (3e-3,1e-3):
        R=ch(1e-9,r); print('r',r,'area of change / r',(R.sum(0)/r).round(3),'cost/r: with max K',k*np.abs(K).sum(1).max()/kd*R.sum()/r,'by band',k*sum(abs(K[l,0])*R[l,0]+abs(K[l,1])*(R[l,0]+R[l,1])+abs(K[l,3])*R[l,1] for l in range(12))/kd/r,'proved',k*np.abs(K).sum(1).max()/kd*4)
