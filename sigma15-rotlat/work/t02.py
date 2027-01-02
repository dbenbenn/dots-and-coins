"""t02.py : limits of the pair terms with N kept in the bands 0..2 only for far partners: T02(inf, z) (near partner complete), A02(z); parts DD+DN, NN -> /tmp/rl15/t02.npz"""
import sys; sys.path.insert(0,'rotlat'); from far import *
Z=Q_(1<<17); w=(Z.l<3).to(D); zs=np.unique(np.r_[np.geomspace(.001,.3,25),np.arange(.3,1.4,.05),np.arange(1.4,1.6,.01),np.arange(1.6,1.98,.04),1.99,1.9985,2.0005,2.005,np.arange(2.01,2.1,.01),np.arange(2.1,3.2,.05),np.arange(3.2,4.1,.02),np.arange(4.1,8,.08),np.arange(8,56,1.7)]); o=[]
M,N=Z.MN(Z.X); d=M-N; Nw=N*w
for z in zs:
    v=Z.rot(z,0); M1,N1=Z.MN(v); d1=M1-N1; M2,N2=Z.MN(Z.X+v); d2=M2-N2
    f=lambda a:-(a).sum().item(); o.append([f((Z.KDD*d*d1+Z.KDN*(d*N1+N*d1))*w),f(Z.KNN*Nw*N1),f((Z.KDD*d*d2+Z.KDN*(d*N2+N*d2))*w),f(Z.KNN*Nw*N2)])
o=np.array(o); np.savez('/tmp/rl15/t02.npz',z=zs,o=o)
for z in (.2,.4,1,1.47,1.99,2.005,2.5,3.3,3.8,5,10,30): i=abs(zs-z).argmin(); print('%.3f'%zs[i],o[i].round(3))
