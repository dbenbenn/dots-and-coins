import numpy as np,ctypes as C,os,sys,time; os.environ.setdefault('OMP_NUM_THREADS','2')
H=os.path.dirname(os.path.abspath(__file__)); L=C.CDLL(H+'/libloss.so'); d=C.c_double; P=lambda a:a.ctypes.data_as(C.c_void_p)
q=np.load(H+'/../../q15.npz')['q'].reshape(-1,6)[6:9]; K=np.stack([2*q[:,3],2*q[:,3]+q[:,4],2*(q[:,3]+q[:,4]+q[:,5])],1).copy(); L.setK(P(K))
def hp(p,nt=1440,hx=0.,hr=0.,ht=0.,bv=0): p=np.ascontiguousarray(p); o=np.zeros((len(p),4)); L.hplus(len(p),P(p),nt,d(hx),d(hr),d(ht),bv,P(o)); return o
def pts(n,z,seed=0): r=np.random.default_rng(seed).random((n,4)); return np.stack([2*r[:,0],3**.5*r[:,1],2*np.pi*r[:,2],np.full(n,z) if np.isscalar(z) else z[0]+(z[1]-z[0])*r[:,3]],1)
if __name__=='__main__':
    print(K)
    for z in (.4,1.464,2.001,3.3,3.8):
        p=pts(4000,z); a=hp(p,5760); print('z',z,'mean',a.mean(0).round(3),'max',a[:,0].max().round(2)); b=hp(p,1440); print('  nt 1440: rms err',(b-a)[:,0].std().round(4),(b-a)[:,0].mean().round(4)); b=hp(p,1440,bv=1); print('  binvar 1440',(b-a).mean(0).round(4))
        for h in (.0005,.001,.002): print('  h',h,'X only',(hp(p,5760,h)-a).mean(0).round(3),'w only',(hp(p,5760,0,h,h)-a).mean(0).round(3),'all',(hp(p,5760,h,h,h)-a).mean(0).round(3),flush=True)
