"""fluct.py z.. : fluctuation of the weak pair terms at finite distance: near-far T02(r,z,th) and far-far A02 (x, x+w, |w|=z), r in [56,75], all angles"""
import sys; zz=[float(a) for a in sys.argv[1:]]; sys.path.insert(0,'rotlat'); from far import *; torch.set_num_threads(3)
Z=Q_(1<<15,seed=3); w=(Z.l<3); keep=w.nonzero()[:,0]
for n in ('w','r','y','yh','l','q','a','X','cs','sn','KDD','KDN','KNN'): setattr(Z,n,getattr(Z,n)[keep])
g=np.random.default_rng(5)
for z in zz:
    M1,N1=Z.MN(Z.rot(z,0)); d1=M1-N1; T=[];A=[]
    for k in range(500):
        r=56+19*g.random()**1.5; th=2*np.pi*g.random(); M,N=Z.MN(Z.rot(r*math.cos(th),r*math.sin(th))); d=M-N; T.append(-(Z.KDD*d*d1+Z.KDN*(d*N1+N*d1)+Z.KNN*N*N1).sum().item())
        M2,N2=Z.MN(Z.rot(r*math.cos(th)+z,r*math.sin(th))); d2=M2-N2; A.append(-(Z.KDD*d*d2+Z.KDN*(d*N2+N*d2)+Z.KNN*N*N2).sum().item())
    q=lambda v:' '.join('%.2f'%x for x in np.percentile(v,[0,5,50,95,100])); print('z %.3f near-far (min 5%% median 95%% max) %s | far-far %s'%(z,q(T),q(A)),flush=True)
