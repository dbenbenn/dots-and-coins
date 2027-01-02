"""bump.py K in.npz out.npz [near]: adds to the nodes with |z - 2| < near a nonnegative bump, invariant under the group, at the lattice points and psi = 0 mod 60 degrees
(Gaussian tapers: std SX in x, ST in psi; only m = 0 mod 6), with a height per node such that P >= H + .3 next to the double points (x or x - w next to the lattice while w is next to (2, 0)),
found by a scan at the node itself (three passes). A nonnegative addition cannot create violations, so it may be added at frozen or shared nodes too."""
from polish import *
SX,ST=.02,.05
def kernel(f):
    k2=(2*np.pi)**2*(f.q**2).sum(1); w=np.exp(-k2*SX**2/2); v=np.where(f.m%6==0,np.exp(-(f.m*ST)**2/2),0.)*np.where(f.m>0,2.,1.)
    c=np.outer(w,v); a=(c*np.conj(f.ph))[f.reps].astype(C64); a=f.sym(a); pk=f.at(a,np.zeros((1,3)))[0]; return a/np.float32(pk)
def ringpts(z,nd_=36):
    o=[]; al=(np.arange(nd_)+.37)*2*np.pi/nd_
    for ps in (1e-6,1e-5,1e-4,3e-4,1e-3,2e-3,4e-3,7e-3,.01,.015):
        for rh in (1e-6,1e-4,1e-3,3e-3,7e-3,.012,.02):
            for sh in (0,1): o.append(np.stack([rh*np.cos(al)+sh*z*np.cos(ps),rh*np.sin(al)+sh*z*np.sin(ps),np.full(nd_,ps),np.full(nd_,z)],-1))
    return np.concatenate(o)
def need(f,K,z,a,B):
    q=ringpts(z); h=np.minimum(Hpt(q,K=='E'),hp(q,2880)[:,1 if K=='E' else 0]+.05); g=h-f.at(a,q[:,:3]); i=g.argmax(); b=f.at(B,q[i:i+1,:3])[0]; return g[i],b,q[i]
if __name__=='__main__':
    K,fn,out=sys.argv[1:4]; near=float(sys.argv[4]) if len(sys.argv)>4 else .03; Z=dict(np.load(fn)); f=Fr(n=N,na=NA); B=kernel(f); a=Z['a'].copy()
    x=f.at(B,np.array([[0,0,0],[.01,0,0],[.02,0,0],[.04,0,0],[1,0,0],[0,0,.05],[0,0,.1],[0,0,.3]])); print('kernel: values',x.round(3),'mean %.2e'%B[f.r0,0].real,flush=True)
    for j,z in enumerate(Z['z']):
        if abs(z-2)>=near: continue
        tot=0
        for it in range(3):
            g,b,q=need(f,K,z,a[j],B); h=max(0,g+.3)/max(b,.3); a[j]+=np.float32(h)*B; tot+=h
            print('  z %.6f pass %d: largest H - P %.2f at %s (bump there %.2f), height +%.2f'%(z,it,g,q.round(5),b,h),flush=True)
        print('z %.6f: bump height %.2f, mean +%.4f'%(z,tot,tot*B[f.r0,0].real),flush=True)
    Z['a']=a; np.savez(out,**Z)
