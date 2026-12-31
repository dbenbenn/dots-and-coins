import numpy as np
K=np.array([[149772,81521,-172],[149054,83193,-1733],[129379,76848,-23820],[0,0,-147858],[0,0,-104858],[0,0,-104858],[0,0,-69905],[0,0,-69905],[0,0,-53356],[0,0,-49932],[0,0,-37449],[0,0,-37449]])/2**20
U=10000.  # 10^4 sqrt3 * (Euclid area)/sqrt3
sumK=abs(K[:,0])+2*abs(K[:,1])+abs(K[:,2])
kk=np.max(np.abs(np.c_[K,K[:,0]-K[:,1],K[:,1]-K[:,2]]),1)
kN=np.max(np.abs(np.c_[K[:,0]-K[:,1],K[:,1]-K[:,2]]),1)
l=np.arange(12); t0=np.sqrt(l/36); t1=np.sqrt((l+1)/36); D=t1-t0
q0=np.sqrt(1+l/36); q1=np.sqrt(1+(l+1)/36)
print('now',4*np.sqrt(3)*U*sumK.max())
for nm,k in [('sum|K|',sumK),('max of a change',kk),('only N changes',kN)]:
    for en,dep in [('6 full edges (1.35/2 each)',6*.675),('sum of positive parts 2',1.),('with sqrt(1+t^2)',q1)]:
        print('%-18s %-28s edges %7.0f  center: ends %6.0f, ends with largest k %6.0f, whole strip %6.0f'%(nm,en,U*(k*dep*2*D).sum(),U*(k*.58*2*(q1-q0)).sum(),U*k.max()*.58*2*(q1[-1]-1),U*k.max()*.58*2*q1[-1]))
eps=2e-4
hi=np.sqrt((l+1)/36+.0006); print('Lean form eps<=1/2000: edges',U*(kk*1.0003*np.sqrt(1+hi**2)*2*(hi-t0)).sum())
# the pair term itself, change of the distance eps -> small, by quadrature of the strips
rng=np.random.default_rng(1)
c=np.cos(np.arange(6)*np.pi/3); s=np.sin(np.arange(6)*np.pi/3)
lat=np.array([[2*i+j,j*np.sqrt(3)] for i in range(-6,7) for j in range(-6,7)]); 
def red(x):
    d=lat+x; n=(d**2).sum(1); return d[n<30]
def MN(x,y):
    P=red(x); n=(P**2).sum(1); ip=2*y@P.T; q=np.sqrt((y**2).sum(1))[:,None]
    N=(ip<n).all(1); M=(ip<=q*n).all(1); return M.astype(float)-N,N.astype(float)
T=(np.arange(150)+.5)/150*2*.5775-.5775; d=(np.arange(16)+.5)/16*.7*eps
Y=[];W=[]
for k in range(6):
    dd,tt=np.meshgrid(d,T); u=1-dd; Y.append(np.stack([u*c[k]-tt*s[k],u*s[k]+tt*c[k]],-1).reshape(-1,2)); W.append(np.full(dd.size,(T[1]-T[0])*(d[1]-d[0])))
E=np.concatenate(Y);WE=np.concatenate(W)
def center(b):
    uu,tt=np.meshgrid((np.arange(16)+.5)/16*.7*eps,np.concatenate([1+(np.arange(100)+.5)/100*.155,-1-(np.arange(100)+.5)/100*.155]))
    y=np.stack([uu*np.cos(b)-tt*np.sin(b),uu*np.sin(b)+tt*np.cos(b)],-1).reshape(-1,2); return y,np.full(len(y),.7*eps/16*.155/100)
def change(x,b,s1,s0):
    yc,wc=center(b); y=np.r_[E,yc]; w=np.r_[WE,wc]; q=(y**2).sum(1); ok=(q>=1)&((2*y@np.stack([2*c,2*s])<=4).all(1)); y=y[ok];w=w[ok];q=q[ok]; b_=np.minimum(11,((q-1)*36).astype(int))
    e=np.array([np.cos(b),np.sin(b)]); D1,N1=MN(s1*e,y); D0,N0=MN(s0*e,y); a=D1-D0; n=N1-N0; k=K[b_]
    if x is None: r=np.maximum(0,np.maximum(k[:,0]*a+k[:,1]*n,k[:,1]*a+k[:,2]*n)); r2=np.maximum(0,np.maximum(-k[:,0]*a-k[:,1]*n,-k[:,1]*a-k[:,2]*n))
    else: D,N=MN(x,y); r=D*(k[:,0]*a+k[:,1]*n)+N*(k[:,1]*a+k[:,2]*n); r2=-r
    return U*(w*r).sum()/eps,U*(w*r2).sum()/eps
bb=np.linspace(0,np.pi/3,9)[:-1]
z=np.array([change(None,b,eps,eps*1e-3) for b in bb]); print('worst partner at every point: mean and max over direction',z.mean(0),z.max(0))
z=np.array([change(None,b,eps,eps*.5) for b in bb]); print('eps/2 to eps',z.mean(0),z.max(0))
best=[0,0]
for r in [.1,.5,1,1.6,3]:
  for th in np.arange(0,181,45)*np.pi/180:
    m=np.mean([change(r*np.array([np.cos(b-th),np.sin(b-th)]),b,eps,eps*1e-3) for b in np.linspace(0,2*np.pi,19)[:-1]],0)
    if m[0]>best[0]: best[0]=m[0]; print('V(eps)-V(0): r',r,'theta',round(th*180/np.pi),m[0].round())
    if m[1]>best[1]: best[1]=m[1]; print('V(0)-V(eps): r',r,'theta',round(th*180/np.pi),m[1].round())
