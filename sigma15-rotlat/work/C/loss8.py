"""loss8.py n tol wmin wmax: cell8.h (rules of the Lean checker) against cell7.h: loss at the center (c + r - H), soundness at random points"""
from loss7 import *; L8=C.CDLL(H+'/libloss8.so'); L8.setK(P(K)); L7.setK7(P(K))
def h8(p,h,single=0,ha=None,hz=None): p=np.ascontiguousarray(p); o=np.zeros((len(p),6)); L8.hcell8(len(p),P(p),d(h),d(h/p[0,3] if ha is None else ha),d(h if hz is None else hz),single,P(o)); return o
def ref(p): L2.setO(d(1.),d(2e-5)); a=hc(p,1e-9,.02,ha=1e-9,hz=1e-9)[:,0]; L2.setO(d(1.),d(.003)); return a
if __name__=='__main__':
    a_=sys.argv; n=int(a_[1]) if len(a_)>1 else 2000; L8.setO(d(float(a_[2]) if len(a_)>2 else .005),d(float(a_[3]) if len(a_)>3 else 1e-3),d(float(a_[4]) if len(a_)>4 else .125),d(1.3)); r=np.random.default_rng(3); st=np.zeros(10)
    for z in (.42,1.464,2.0,2.01,1.998):
        p=pts(n,z); 
        for h in (1e-6,.0005,.001,.002,.004):
            if z==2.0: p[:,3]=2+h
            a=ref(p); t=time.time(); o7=h7(p,h); t7=time.time()-t; L8.stat8(P(st)); t=time.time(); o=h8(p,h); t=time.time()-t; L8.stat8(P(st)); u=r.random((n,4))*2-1; u[::2]=np.sign(u[::2]); q=p+u*np.array([h,h,h/p[0,3],h]); b=ref(q); e=o[:,0]+o[:,5]+(o[:,1:5]*u).sum(1)-b; i=e.argmin(); l=o[:,0]+o[:,5]-a; l7=o7[:,0]-a
            print('z %.3f h %.4g loss: cell8 mean %.3f q.5 %.3f q.9 %.3f q.99 %.3f | cell7 mean %.3f %.3f %.3f | min(bound-H) %.4f at %d %s | us %.0f (7: %.0f), S %.0f pieces %.0f'%(z,h,l.mean(),*np.quantile(l,[.5,.9,.99]),l7.mean(),*np.quantile(l7,[.5,.99]),e[i],i,p[i].round(4).tolist(),t*1e6/n,t7*1e6/n,st[0]/n,st[1]/n),'F',(st[2:7]/n).round(1),flush=True)
