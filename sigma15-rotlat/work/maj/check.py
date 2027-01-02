"""check.py K OUT n [seed]: independent check of the exported wd files: reads integers, evaluates TP with the formula of PrB (phs, ch) at random points and near singular points, in the cells with linear interpolation; symmetry; H by hcell with fine tolerance"""
from polish import *
def rd(fn):
    L=open(fn).read().split(); P0=int(L[0]); A=np.array(L[1:],np.int64).reshape(-1,5); return P0/2**30,A
def TP(P0,A,p):
    L_=A[:,2].max()+1; a,b,m=A[:,0].reshape(-1,L_),A[:,1].reshape(-1,L_),A[:,2].reshape(-1,L_); assert (m==np.arange(L_)).all() and (a==a[:,:1]).all() and (b==b[:,:1]).all(); C=A[:,3].reshape(-1,L_)/2**30; D_=A[:,4].reshape(-1,L_)/2**30; a,b=a[:,0].astype(float),b[:,0].astype(float); ch=np.arctan2(b/S3,a); g=(C-1j*D_)*np.exp(-1j*np.outer(ch+np.pi/2,np.arange(L_))); v=np.zeros(len(p))
    for k in np.array_split(np.arange(len(p)),max(1,len(p)//500)): X=np.exp(1j*np.pi*(np.outer(p[k,0],a)+np.outer(p[k,1]/S3,b))); v[k]=np.einsum('iq,iq->i',X,np.exp(1j*np.outer(p[k,2],np.arange(L_)))@g.T).real     # x.2 of PQ = y / sqrt 3
    return P0+v
if __name__=='__main__':
    K,out,n=sys.argv[1],sys.argv[2],int(sys.argv[3]); rg=np.random.default_rng(int(sys.argv[4]) if len(sys.argv)>4 else 11); zs=sorted(float(x.split('-')[2][:-4]) for x in os.listdir(out) if x.startswith('wd-%s-'%K)); w0=float('inf'); prev=None
    for c in cells(K):
        if not any(abs(c[0]-z)<6e-7 for z in zs) or not any(abs(c[1]-z)<6e-7 for z in zs): continue
        T=[rd(out+'/wd-%s-%.7f.txt'%(K,z)) for z in c[:2]]; p=cand(rg,n,[c[0],c[1]]); q=np.c_[p[:,:3],zof(c[:2],p)]; v=(1-p[:,4])*TP(*T[0],p)+p[:,4]*TP(*T[1],p); g=v-Hs(q,K=='E'); r=p[:100].copy(); x,y=r[:,0].copy(),r[:,1].copy(); r[:,0]=x/2-S3/2*y; r[:,1]=S3/2*x+y/2; r[:,2]+=np.pi/3; e1=abs(TP(*T[0],r)-TP(*T[0],p[:100])).max(); r=p[:100].copy(); r[:,1]*=-1; r[:,2]*=-1; e2=abs(TP(*T[0],r)-TP(*T[0],p[:100])).max()
        i=g.argmin(); print('%s [%.6f, %.6f] P - H: min %.3f quantiles .0001 .001 .01: %s mean %.3f; symmetry %.1e %.1e; worst %s'%(K,c[0],c[1],g[i],np.quantile(g,[1e-4,1e-3,.01]).round(3),g.mean(),e1,e2,p[i].round(4)),flush=True)
