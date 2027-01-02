# bound(delta) >= H at random points of random cells, all sizes
import sys; sys.path.insert(0,'.'); from loss2 import *
r=np.random.default_rng(int(sys.argv[1])); L2.setO(d(1.),d(.003))
for h in (.0003,.001,.003,.008):
    for z0,z1 in ((.25,.57),(1.43,1.56),(1.99,2.03)):
        N=60000; p=pts(N,(z0,z1),int(r.integers(1<<30))); 
        if h<.002: p[:N//3,2]=np.round(p[:N//3,2]/(np.pi/3))*np.pi/3+r.normal(size=N//3)*.01; p[N//3:N//2,:2]=r.normal(size=(N//2-N//3,2))*.02
        o=hc(p,h,.06,ha=h,hz=h); u=r.random((N,4))*2-1; u[::2]=np.sign(u[::2]); q=p+u*h; L2.setO(d(1.),d(2e-5)); a=hc(q,1e-9,.02,ha=1e-9,hz=1e-9); L2.setO(d(1.),d(.003)); e=o[:,0]+(o[:,1:5]*u).sum(1)-a[:,0]; i=e.argmin(); print(h,z0,'min of bound - H %.4f'%e.min(),'mean %.3f'%e.mean(),p[i].round(4),u[i].round(2))
