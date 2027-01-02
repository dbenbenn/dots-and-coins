"""phasefree.py : Fourier coefficients of the one-partner function s'(X) (bands 0..2) on the torus: size of the oscillation at 56 with and without phases"""
import sys; sys.path.insert(0,'rotlat'); from far import *; torch.set_num_threads(4)
n=192; Z=Q_(1<<13); k=(Z.l<3).nonzero()[:,0]; q=Z.q[k]; w=Z.w[k]; y=Z.y[k]; yh=Z.yh[k]; r2=Z.r[k]**2; a=-(q[:,1]+q[:,3])*w; b=(q[:,2]+q[:,4]+q[:,5])*w
u=torch.arange(n,dtype=D)/n; s=torch.zeros(n,n,dtype=D)
def d2(p):
    b_=torch.round(p[...,1]/S3); X=p[...,0]-b_; Y=p[...,1]-b_*S3; m=None
    for c in (-1,0,1): X_=X-c; X_=X_-2*torch.round(X_/2); v=X_**2+(Y-c*S3)**2; m=v if m is None else torch.minimum(m,v)
    return m
for i in range(n):
    X=torch.stack([2*u[i]+u,S3*u],1)[:,None]; M=(d2(X-yh)>=1).to(D); N=(d2(X-y)>=r2).to(D)*M; s[i]=(M*a-N*b).sum(1)*2/13
print('mean',s.mean().item(),'max',s.max().item(),'min',s.min().item())
F=torch.fft.fft2(s)/n/n; f=torch.fft.fftfreq(n,1/n); I,J=torch.meshgrid(f,f,indexing='ij')          # X = 2u e1-part: phase 2 pi (i u + j v), X=(2u+v, sqrt3 v): |q|^2 = (i/2)^2 + ((j - i/2)/sqrt3)^2
Qn=torch.sqrt((I/2)**2+((J-I/2)/S3)**2); m=Qn>0; A=F.abs()
for Qm in (2,4,8,16,40): z=m&(Qn<=Qm); print('|q|<=%g: waves %d, sum|c| %.2f, phase-free at 56: %.2f, at 200: %.2f'%(Qm,z.sum(),A[z].sum(),(A[z]*torch.sqrt(1/(math.pi**2*Qn[z]*56))).sum(),(A[z]*torch.sqrt(1/(math.pi**2*Qn[z]*200))).sum()))
np.save('/tmp/rl15/s2d.npy',s.numpy())
