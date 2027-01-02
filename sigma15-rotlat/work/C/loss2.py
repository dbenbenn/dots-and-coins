from loss1 import *; L2=C.CDLL(H+'/libloss5.so'); L2.setK2(P(K))
def hc(p,h,wb=.03,single=0,ha=None,hz=None): p=np.ascontiguousarray(p); o=np.zeros((len(p),8)); L2.hcell(len(p),P(p),d(h),d(h/p[0,3] if ha is None else ha),d(h if hz is None else hz),d(wb),single,P(o)); return o
if __name__=='__main__':
    for z in (.4,1.464,2.001,2.02):
        p=pts(20000,z); a=hp(p,11520); o=hc(p,1e-7,.01); e=o[:,0]-a[:,0]; print('z',z,'point: mean H %.4f, cell2 at a point: mean err %.4f, min %.3f max %.3f'%(a[:,0].mean(),e.mean(),e.min(),e.max())); i=np.argsort(e)[:3]; print('  worst low',p[i].round(4).tolist(),o[i][:,[0,5,6,7]].round(3).tolist(),a[i].round(3).tolist())
        for h in (.0005,.001,.002,.004): t=time.time(); o=hc(p,h); t=time.time()-t; print('  h %.4f: value at the center - H: mean %.4f, quantiles .5 .9 .99 %s; %.1f us'%(h,(o[:,0]-a[:,0]).mean(),np.quantile(o[:,0]-a[:,0],[.5,.9,.99]).round(3),t*2e6/len(p)),flush=True)
