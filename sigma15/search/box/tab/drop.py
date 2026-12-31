"""drop.py n,nu,ns,f r,s ... : which positive products (D D', D N', N D', by band) pay: a product with K > 0 may be replaced by 0. Mean over the angle (corner 0,0) of the bound for each choice"""
import sys; sys.path[:0]=['box/tab']; from gram import *; torch.set_num_threads(2); n,nu,ns=map(int,sys.argv[1].split(',')[:3]); f=float(sys.argv[1].split(',')[3]); rf=lambda z:np.fft.rfft(z)
def one(p):
    r,s=map(float,p.split(',')); c=[(x-h0(x)*f/2,x+h0(x)*f/2) for x in (r,s)]; Z=Strings(c,n,nu,ns,0,P=4,DM=6); T={}
    for b in range(nu):
        sl=Z.sl[b]; W=Z.W[b]; A,B=[rf(np.asarray(Z.m[i,Z.of[b]:Z.of[b+1]])/256.) for i in (0,1)]
        for x in range(len(sl)):
            for y in range(len(sl)):
                if sl[x,1]!=sl[y,1]: continue
                l=sl[x,1]//ns; k=W[x]*KM[l,sl[x,0],sl[y,0]]; N=sl[x,0] and sl[y,0]; a=abs(k); e=lambda u,v:np.fft.irfft(A[x,u].conj()*B[y,v],n)/n; C=e(7,10) if N else e(8,11); C=np.maximum(C,np.roll(C,1)); t=-k*e(0,0)+a*(C+e(2,3)+e(4,2)+e(5,6)+e(6,5)+e(4,9)); t=(t+np.roll(t[::-1],1))/2; q=('DN'[sl[x,0]]+'DN'[sl[y,0]],l,k>0); T[q]=T.get(q,0)+t[:n//2+1]
    base=sum(v for q,v in T.items() if q[0]=='NN'); al={q:v for q,v in T.items() if q[0]!='NN' and q[2]}; neg=sum(v for q,v in T.items() if q[0]!='NN' and not q[2]) if any(q[0]!='NN' and not q[2] for q in T) else 0; ty={t:sum(v for q,v in al.items() if q[0]==t) for t in ('DD','DN','ND')}; near=base+neg+sum(ty.values()); far=base+neg
    best=far+sum(np.minimum(0,0)+(v if v.mean()<0 else 0) for v in ty.values()); band=far+sum((v if v.mean()<0 else 0*v) for v in al.values()); ang=far+sum(np.minimum(v,0) for v in al.values()); g=lambda v:'%.2f (max %.1f)'%(v.mean(),v.max())
    return '%s: near %s far %s | by type %s [%s] | by type and band %s [%s] | also by angle %s'%(p,g(near),g(far),g(best),' '.join(t for t,v in ty.items() if v.mean()<0),g(band),' '.join('%s%d'%q[:2] for q,v in al.items() if v.mean()<0),g(ang))
from concurrent.futures import ThreadPoolExecutor
for z in ThreadPoolExecutor(4).map(one,sys.argv[2:]): print(z,flush=True)
