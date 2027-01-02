"""phi1.py: Phi_tr of cert-o31 for triangles with far sides, T and S in the limit of equidistribution; the parts"""
import sys; sys.path.insert(0,'rotlat'); from far import *
d=torch.load('box/tab/cert-o31.pt',weights_only=False,map_location='cpu'); L=d['L'].double(); nd=d['nodes'].double(); NM=L.shape[0]; M=torch.einsum('mik,mjk->mij',L,L); C1=-22.82118
def hat(r): r=min(max(r,.001),56-1e-9); i=int(np.clip(np.searchsorted(nd.numpy(),r,'right')-1,0,len(nd)-2)); a=(r-nd[i].item())/(nd[i+1]-nd[i]).item(); return i,a
def P(x,y,u):
    i,a=hat(x); j,b=hat(y); K=(1-a)*(1-b)*M[:,i+1,j+1]+a*(1-b)*M[:,i+2,j+1]+(1-a)*b*M[:,i+1,j+2]+a*b*M[:,i+2,j+2]; return 2*(K*torch.cos(math.acos(max(-1,min(1,u)))*torch.arange(NM,dtype=D))).sum().item()
def lin(x):
    i,a=hat(x); D_=M.sum(0); q=(1-a)**2*D_[i+1,i+1]+2*a*(1-a)*D_[i+1,i+2]+a*a*D_[i+2,i+2]; return 2*(q+2*((1-a)*M[0,0,i+1]+a*M[0,0,i+2])).item()/13
C0=C1+3*M[0,0,0].item()/91
if __name__=='__main__':
    F=60.; print('const',C1,C0,'lin(56)',lin(56),'P(56,56)',P(56,56,1),P(56,56,0))
    Z=Q_(1<<18); X2=torch.stack([2*Z.U[:,5]+((Z.U[:,3]*7.77+Z.U[:,2])%1),S3*((Z.U[:,3]*7.77+Z.U[:,2])%1)],1); Si=Z.S(Z.X); g=np.load('box/tab/g41/T.pt.side.npz')
    ind=Z.T(Z.X,X2); print('three far: kernels+const %.3f, S %.3f, T %.3f'%(C0+3*lin(56)+3*P(56,56,0),3*Si,3*ind), 'slope: per unit of T 1, of S 1')
    print('two far, third side z: Phi, Phi without T, S(z), T(inf,z), A(z)')
    for z in (.0005,.001,.003,.01,.03,.1,.2,.5,.8,1,1.2,1.46,1.7,1.99,2.001,2.05,2.2,2.5,3,3.4,3.5,4,4.01,4.5,5.3,5.5,6,7,8,10,12,14,18,24,28,30,35,40,45,50,55):
        k=C0+2*lin(56)+lin(z)+P(56,56,1)+2*P(56,z,0); s=np.interp(z,g['g'],g['s']); t=Z.T(Z.X,Z.rot(z,0)); a=Z.T(Z.X,Z.X+Z.rot(z,0)); print('%7g %8.3f %8.3f %7.3f %7.3f %7.3f   trivial NN: %.3f %.3f'%(z,k+2*Si+s+2*t+a,k+2*Si+s,s,t,a,Z.T(Z.X,Z.rot(z,0),True)[2],Z.T(Z.X,Z.X+Z.rot(z,0),True)[2]),flush=True)
