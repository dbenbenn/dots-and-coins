"""phi2.py: far partners (r > 56) lose their N in the bands >= 3; T of a pair with a far partner: only the NN part of bands 0..2, bounded by the mean of N"""
import sys; sys.path.insert(0,'rotlat'); from phi1 import *
Z=Q_(1<<20); q=Z.q; nw=1e4
def Sp(x,keep):   # one-partner term with N kept in the bands < keep
    M_,N=Z.MN(x); k=(Z.l<keep); return -2/13*(Z.w*((q[:,1]+q[:,3])*M_+(q[:,2]+q[:,4]+q[:,5])*N*k)).sum().item()
def B(x,keep): M_,N=Z.MN(x); return -(Z.KNN*N*(Z.l<keep)).sum().item()
print('area per band *1e4',[round((Z.w*(Z.l==l)).sum().item(),1) for l in range(12)])
for keep in (2,3,4,12): print('keep',keep,'S inf %.3f  B inf %.3f'%(Sp(Z.X,keep),B(Z.X,keep)))
M_,N=Z.MN(Z.X); print('crescent bound 2/13 kappa sum_{l<3} (M-N): %.3f'%(2/13*(Z.w*(Z.l<3)*(M_-N)).sum().item()), 'M part',2/13*(Z.w*(Z.l<3)*M_).sum().item())
rs=np.r_[np.linspace(56,60,161),np.linspace(60,120,601)]; v=[Sp(Z.rot(r,0),3) for r in rs]; j=np.argsort(v)[::-1][:5]; print('S\' max on [56,120]',[(round(rs[i],3),round(v[i],3)) for i in j],'mean',np.mean(v))
g=np.load('box/tab/g41/T.pt.side.npz')
si,b=Sp(Z.X,3),B(Z.X,3); print('three far',C0+3*lin(56)+3*P(56,56,0)+3*si+3*b)
w=[]
for z in np.r_[np.geomspace(.0005,.3,30),np.arange(.3,56,.01)]:
    k=C0+2*lin(56)+lin(z)+P(56,56,1)+2*P(56,z,0); w.append((k+2*si+np.interp(z,g['g'],g['s'])+3*b,z))
w.sort(reverse=True); print('two far (S inf): worst',[(round(a,2),round(z,3)) for a,z in w[:400:25]])
