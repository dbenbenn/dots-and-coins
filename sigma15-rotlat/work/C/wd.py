"""wd.py c.npz node out.txt: the waves (a b m C D, unit 2^-30) of one node of a majorant npz, in the order of the P side (blocks of (a, b), m = 0..M)"""
import numpy as np,sys
def waves(f,node):
    Z=np.load(f); c=Z['c'][node].astype(complex); q=Z['q']; a=np.rint(2*q[:,0]).astype(int); b=np.rint(2*q[:,1]*3**.5).astype(int)
    assert np.allclose(a,2*q[:,0]) and np.allclose(b,2*q[:,1]*3**.5) and ((a+b)%2==0).all()
    m=np.arange(c.shape[1]); ch=np.arctan2(b/3**.5,a); cc=c*np.exp(1j*m*(ch+np.pi/2)[:,None]); C=np.rint(cc.real*2**30).astype(np.int64); D=np.rint(-cc.imag*2**30).astype(np.int64)
    return a,b,C,D,float(Z['z0'])+node*float(Z['dz'])
if __name__=='__main__':
    a,b,C,D,z=waves(sys.argv[1],int(sys.argv[2])); o=np.lexsort((b,a))
    with open(sys.argv[3],'w') as F:
        for i in o:
            for k in range(C.shape[1]): F.write('%d %d %d %d %d\n'%(a[i],b[i],k,C[i,k],D[i,k]))
    print('z',z,'waves',len(o),'sum|c|',(np.hypot(C,D)/2**30).sum())
