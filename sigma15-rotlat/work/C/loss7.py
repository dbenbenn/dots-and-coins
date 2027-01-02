"""loss7.py: cell7.h (rules of the Lean checker) against cell5.h: loss at the center, soundness at random points of the cell"""
from loss2 import *; import os; L7=C.CDLL(H+'/libloss7.so'); L7.setK7(P(K))
def h7(p,h,single=0,ha=None,hz=None): p=np.ascontiguousarray(p); o=np.zeros((len(p),5)); L7.hcell7(len(p),P(p),d(h),d(h/p[0,3] if ha is None else ha),d(h if hz is None else hz),single,P(o)); return o
def val(o,p,q): f=lambda p:np.stack([p[:,3]*np.cos(p[:,2]),p[:,3]*np.sin(p[:,2])/3**.5],1); dx=(q[:,:2]-p[:,:2])/[1,3**.5]; dw=f(q)-f(p); return o[:,0]+(o[:,1:3]*dx).sum(1)+(o[:,3:]*dw).sum(1)
if __name__=='__main__':
    L7.setKT(d(float(os.environ.get('KT','1.3'))))
    n=int(sys.argv[1]) if len(sys.argv)>1 else 3000; L7.setO7(d(float(sys.argv[2]) if len(sys.argv)>2 else .005),int(sys.argv[3]) if len(sys.argv)>3 else 8); r=np.random.default_rng(3); st=np.zeros(10)
    for z in (.42,1.464,2.0,2.01,1.998):
        p=pts(n,z); L2.setO(d(1.),d(2e-5)); a=hc(p,1e-9,.02,ha=1e-9,hz=1e-9)[:,0]; L2.setO(d(1.),d(.003)); 
        for h in (1e-6,.0005,.001,.002,.004):
            if z==2.0: p[:,3]=2+h
            if z==2.0: L2.setO(d(1.),d(2e-5)); a=hc(p,1e-9,.02,ha=1e-9,hz=1e-9)[:,0]; L2.setO(d(1.),d(.003))
            o5=hc(p,h,.06); L7.stat7(P(st)); t=time.time(); o=h7(p,h); t=time.time()-t; L7.stat7(P(st)); u=r.random((n,4))*2-1; u[::2]=np.sign(u[::2]); q=p+u*np.array([h,h,h/p[0,3],h]); L2.setO(d(1.),d(2e-5)); b=hc(q,1e-9,.02,ha=1e-9,hz=1e-9)[:,0]; L2.setO(d(1.),d(.003)); e=val(o,p,q)-b; i=e.argmin()
            print('z %.3f h %.4g loss: cell7 mean %.3f q.5 %.3f q.9 %.3f q.99 %.3f | cell5 mean %.3f | min(bound-H) %.4f at %s | %.0f us, ev %.0f bins %.0f'%(z,h,(o[:,0]-a).mean(),*np.quantile(o[:,0]-a,[.5,.9,.99]),(o5[:,0]-a).mean(),e[i],p[i].round(4).tolist(),t*1e6/n,st[0]/n,st[1]/n),'fails',(st[2:7]/n).round(1),flush=True)
