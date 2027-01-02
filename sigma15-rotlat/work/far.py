"""far.py: S and T by quasi-random quadrature, near, far, and in the limit of equidistribution. Units of box/train2.py (Phi_tr = 2 Phi_Lean)."""
import numpy as np,torch,math,sys,os
torch.set_num_threads(8); S3=3**.5; D=torch.float64
AK=[(1048404,172),(1043376,3466),(905654,71461)]
import os
q=np.load(os.path.dirname(os.path.abspath(__file__))+'/../q15.npz')['q'].reshape(-1,6)
Q=torch.tensor(q[6:18].copy())   # bands 0..11: c0 cM cN cMM cMN cNN
def smp(N,seed=1):
    e=torch.quasirandom.SobolEngine(6,scramble=True,seed=seed); return e.draw(N,dtype=D)
class Q_:
    def __init__(s,N,seed=1):
        U=s.U=smp(N,seed); u=(U[:,0]-.5)*math.pi/3; hx=1/torch.cos(u)**2; n2=1+(hx-1)*U[:,1]; s.w=math.pi*(hx-1)*1e4/N  # area = (1/2)(hx-1) du * 6 sectors * pi/3
        s.r=n2.sqrt(); s.y=torch.stack([s.r*torch.cos(u),s.r*torch.sin(u)],1); s.yh=torch.stack([torch.cos(u),torch.sin(u)],1); l=((n2-1)*36).long().clamp(0,11); s.q=Q[l]; s.l=l
        s.a=2*math.pi*U[:,2]; s.X=torch.stack([2*U[:,3]+U[:,4],S3*U[:,4]],1)     # uniform on the torus
        s.cs=torch.cos(s.a); s.sn=torch.sin(s.a)
        s.KDD=2*s.q[:,3]*s.w; s.KDN=(2*s.q[:,3]+s.q[:,4])*s.w; s.KNN=2*(s.q[:,3]+s.q[:,4]+s.q[:,5])*s.w
    def rot(s,x,y): return torch.stack([s.cs*x-s.sn*y,s.sn*x+s.cs*y],1)
    def MN(s,x):
        def d2(p):
            b=torch.round(p[:,1]/S3); X=p[:,0]-b; Y=p[:,1]-b*S3; m=None   # nearest lattice point: try three rows
            for k in (-1,0,1):
                X_=X-k; X_=X_-2*torch.round(X_/2); v=X_**2+(Y-k*S3)**2; m=v if m is None else torch.minimum(m,v)
            return m
        N=(d2(x-s.y)>=s.r**2).to(D); M=(d2(x-s.yh)>=1).to(D); return M,N*M
    def S(s,x):
        M,N=s.MN(x); return -2/13*(s.w*((s.q[:,1]+s.q[:,3])*M+(s.q[:,2]+s.q[:,4]+s.q[:,5])*N)).sum().item()
    def T(s,x,y,parts=False):
        M,N=s.MN(x); M1,N1=s.MN(y); d,d1=M-N,M1-N1
        o=[-(s.KDD*d*d1).sum().item(),-(s.KDN*(d*N1+N*d1)).sum().item(),-(s.KNN*N*N1).sum().item()]; return o if parts else sum(o)
if __name__=='__main__':
    np.set_printoptions(precision=5,suppress=True); print(Q.numpy()); Z=Q_(1<<20)
    print('S inf',Z.S(Z.X)); z=np.load('box/tab/g41/T.pt.side.npz')
    for r in (3.,10.,30.,55.9,56.): print(r,Z.S(Z.rot(r,0)),np.interp(r,z['g'],z['s']))
    X2=torch.stack([2*Z.U[:,5]+((Z.U[:,3]*7.77+Z.U[:,2])%1),S3*((Z.U[:,3]*7.77+Z.U[:,2])%1)],1); print('T inf inf indep',Z.T(Z.X,X2,True))
    for r in (.01,.1,.5,1,1.5,2.01,2.5,3,4,6,8,10,15,20,30,40,56): print('z %5g  T(inf,z) %s   A(z) %s'%(r,np.array(Z.T(Z.X,Z.rot(r,0),True)),np.array(Z.T(Z.X,Z.X+Z.rot(r,0),True))),flush=True)
