"""adapt2.py c.npz hx single maxd look n eps..: adaptive check on n random base cells"""
import sys,time; from loss1 import *; LB=C.CDLL(H+'/libadapt2.so'); LB.setK2(P(K)); F_=C.c_double
from adapt import cheb
class SerC:
    def __init__(s,f): Z=np.load(f); s.c=Z['c'].astype(complex); s.q=Z['q']; s.m=np.arange(int(Z['MM'])+1); s.z0,s.dz=float(Z['z0']),float(Z['dz']); s.mean=Z['mean']
    def loss(s): i=np.argmin(abs(s.q).sum(1)); return s.c[:,i,0].real-s.mean
from adapt import Ser; SerC.local=Ser.local
def run2(S,cen,hx,eps,single,maxd,look,d=5,pol=None,z0=None,dz=None):
    ha=hx/(S.z0+S.dz); pol=S.local(cen,hx,ha,d) if pol is None else pol; o=np.zeros((len(cen),4)); lev=np.zeros(64); t=time.time(); LB.adapt2(len(cen),P(cen),P(pol),d,F_(S.z0),F_(S.dz),F_(hx),F_(ha),F_(eps),single,maxd,look,P(o),P(lev)); return o,lev,pol,time.time()-t
if __name__=='__main__':
    a=sys.argv; S=SerC(a[1]); hx=float(a[2]); single,maxd,look,n=map(int,a[3:7]); rng=np.random.default_rng(1); cen=np.stack([2*rng.random(n),3**.5*rng.random(n),2*np.pi*rng.random(n)],1); pol=None; ha=hx/(S.z0+S.dz); print('loss of the majorant at the nodes',S.loss().round(3))
    tot=2*3**.5*2*np.pi/((2*hx)**2*2*ha)/12/S.dz
    for eps in map(float,a[7:]):
        o,lev,pol,e=run2(S,cen,hx,eps,single,maxd,look,pol=pol); print('eps %.2f: nodes/base cell %.1f (median %.0f, max %.0f), evals %.0f, us/eval %.1f; failing base cells %.4f, failed volume %.2e; per unit z: %.2e nodes, %.0f thread h at 10 us/node'%(eps,o[:,0].mean(),np.median(o[:,0]),o[:,0].max(),o[:,2].mean(),2e6*e/o[:,2].sum(),(o[:,1]>0).mean(),o[:,3].mean(),tot*o[:,0].mean(),tot*o[:,0].mean()*1e-5/3600),' levels',' '.join('%.3g'%(l/n) for l in lev[:maxd+1]),flush=True)
