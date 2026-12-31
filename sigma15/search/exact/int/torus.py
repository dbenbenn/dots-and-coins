"""torus.py : S(r) as the mean over the circle of radius r of one function F on the plane with the period of the lattice (unit 1e4 / area as in loss1.py).
For X = r e(alpha), p = l + X: the closed disk of radius |y| about y contains p iff 2 y.p >= |p|^2, a half plane for y. So -Sterm(r) = mean over alpha of F(X), F(t) = sum over bands of the integral over y of a M(t, y) - b N(t, y), a = -K1_D, b = a + K1_N.
  ./py exact/int/torus.py G NY r ...   : grid of G x G nodes on the torus, NY radial by 4 NY angular samples of y per sector; S by bilinear interpolation, for the grids G, G/2, G/4"""
import sys; sys.path[:0]=['exact/int']; import numpy as np, torch, files as F
torch.set_num_threads(8); G,NY=int(sys.argv[1]),int(sys.argv[2]); K1=np.array(F.rule()[1])/2**20
# y in one of the 12 sectors, angle u in [0, pi/6], 1 <= |y| <= 1/cos u ; bands of |y|^2 of width 1/36
na=4*NY; u=(np.arange(na)+.5)/na*np.pi/6; Y=[];W=[];A=[];B=[]
for x in u:
    q=1/np.cos(x)**2; e=np.r_[1+np.arange(0,int((q-1)*36)+1)/36,q]
    for l in range(len(e)-1):
        if e[l+1]-e[l]<1e-12: continue
        m=max(1,int(np.ceil((e[l+1]-e[l])*36*NY/12))); s=e[l]+(np.arange(m)+.5)/m*(e[l+1]-e[l]); a=-K1[min(l,11)][0]; b=a+K1[min(l,11)][1]
        Y+=[(np.sqrt(v)*np.cos(x),np.sqrt(v)*np.sin(x)) for v in s]; W+=[(e[l+1]-e[l])/m/2*(np.pi/6/na)]*m; A+=[a]*m; B+=[b]*m
Y,W,A,B=map(lambda v:np.array(v),(Y,W,A,B)); print(len(Y),'points y, area of the sector',W.sum(),'exact',(1/np.sqrt(3)-np.pi/6)/2)
# hexagon with edge centers at angle 0, 60, ...: lattice (2,0),(1,sqrt3)
sec=[(s,k) for s in (1,-1) for k in range(6)]; L=[(2*i+j,j*np.sqrt(3)) for i in range(-3,4) for j in range(-3,4)]
def Fval(t):
    """F at points t (N, 2), averaged over the 12 sectors"""
    out=torch.zeros(len(t),dtype=torch.float64); t=torch.tensor(t); yy=torch.tensor(Y); wa=torch.tensor(W*A); wb=torch.tensor(W*B); qq=(yy**2).sum(1); uu=yy/qq.sqrt()[:,None]
    P=t[:,None]+torch.tensor(L,dtype=torch.float64)[None]                 # N, l, 2
    for s,k in sec:
        c,d=np.cos(k*np.pi/3),np.sin(k*np.pi/3); R=torch.tensor([[c,-d],[d,c]],dtype=torch.float64)@torch.tensor([[1.,0],[0,s]],dtype=torch.float64); yr=yy@R.T; ur=uu@R.T
        for i in range(0,len(t),256):
            p=P[i:i+256]; h=(p**2).sum(2)/2; near=(h.min(0)[0]<2.7); p,h=p[:,near],h[:,near]
            hitN=torch.zeros(len(p),len(Y),dtype=torch.bool); hitM=torch.zeros(len(p),len(Y),dtype=torch.bool)
            for j in range(p.shape[1]): hitN|=(p[:,j]@yr.T)>=h[:,j:j+1]; hitM|=(p[:,j]@ur.T)>=h[:,j:j+1]
            out[i:i+256]+=(~hitM).double()@wa-(~hitN).double()@wb
    return out.numpy()*1e4
g=np.arange(G)/G; a,b=np.meshgrid(g,g,indexing='ij'); T=np.stack([2*a.ravel()+b.ravel(),np.sqrt(3)*b.ravel()],1); FF=Fval(T).reshape(G,G); print('F from %.1f to %.1f'%(FF.min(),FF.max()),flush=True)
np.save('/tmp/FF_%d.npy'%G,FF)
def S(r,st):
    H=FF[::st,::st]; g=len(H); n=int(max(4096,64*r*g)); al=(np.arange(n)+.5)/n*2*np.pi; x,y=r*np.cos(al),r*np.sin(al); b=y/np.sqrt(3); a=(x-b)/2; a,b=a%1*g,b%1*g; i,j=a.astype(int)%g,b.astype(int)%g; e,f=a-np.floor(a),b-np.floor(b); k,l=(i+1)%g,(j+1)%g
    return ((1-e)*(1-f)*H[i,j]+e*(1-f)*H[k,j]+(1-e)*f*H[i,l]+e*f*H[k,l]).mean()
for r in map(float,sys.argv[3:]): print('r = %.4f: S on the grids G, G/2, G/4, G/8: '%r,*['%.3f'%S(r,s) for s in (1,2,4,8)],flush=True)
