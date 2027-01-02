"""ptmin.py w0 w1 z0n z1n single eps J i2 i1 zl zh [n]: min of P + eps - H (floats) on random points of one root box of prot
(waves files of C/wd.py, nodes z0n z1n, linear in z); prints min, quantiles, argmin"""
import sys,os,numpy as np
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','maj')); os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','maj'))
from polish import Hpt,hp,near,S3
def rd(f): return np.loadtxt(f,dtype=np.int64).reshape(-1,5)
def TP(A,p):
    a,b,m=A[:,0].astype(float),A[:,1].astype(float),A[:,2].astype(float); ch=np.arctan2(b/S3,a); g=(A[:,3]-1j*A[:,4])/2**30*np.exp(-1j*m*(ch+np.pi/2)); v=np.zeros(len(p))
    for k in np.array_split(np.arange(len(p)),max(1,len(p)//200)):
        v[k]=(np.exp(1j*(np.pi*(np.outer(p[k,0],a)+np.outer(p[k,1]/S3,b))+np.outer(p[k,2],m)))@g).real
    return v
def run(A0,A1,z0n,z1n,single,eps,J,i2,i1,zl,zh,n,rg):
    x=(2*i1+2*rg.random(n))/256; x2=(2*i2+2*rg.random(n))/512; ps=np.pi*(J-128+256*rg.random(n))/65536; z=zl+(zh-zl)*rg.random(n)
    p=np.c_[x,S3*x2,ps]; t=(z-z0n)/(z1n-z0n); P=(1-t)*TP(A0,p)+t*TP(A1,p)+eps; q=np.c_[p,z]; h=Hpt(q,single)
    i=np.flatnonzero(near(q)<1e-3)
    if len(i): h[i]=np.minimum(h[i],hp(q[i],23040)[:,1 if single else 0]+.003)
    return P-h,q
if __name__=='__main__':
    a=sys.argv; A0,A1=rd(a[1]),rd(a[2]); z0n,z1n=float(a[3]),float(a[4]); single=a[5]=='1'; eps=float(a[6]); J,i2,i1=int(a[7]),int(a[8]),int(a[9]); zl,zh=float(a[10]),float(a[11]); n=int(a[12]) if len(a)>12 else 20000
    g,q=run(A0,A1,z0n,z1n,single,eps,J,i2,i1,zl,zh,n,np.random.default_rng(1)); i=g.argmin()
    print('min %.3f q.001 .01 .1 %s at %s'%(g[i],np.quantile(g,[.001,.01,.1]).round(3),q[i].round(5)))
