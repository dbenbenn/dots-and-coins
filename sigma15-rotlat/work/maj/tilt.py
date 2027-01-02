"""tilt.py: the same dual ascent, but the linear functional to be minimized is the sup over (r, phi) of the scan (weights over (r, phi) by softmax, averaged)"""
from solve import *
def rho(S,w):
    """polynomial of the measure w[r, phi] (sum 1): L(P) = mean(P rho)"""
    f=S.f; c=w@S.co.T   # [r, m]
    A=np.stack([S.B[m].T@c[:,m] for m in range(f.M+1)],1)*np.where(f.m>0,2,1); ix=np.searchsorted(S.sh,f.N[f.reps]).clip(0,len(S.sh)-1); a=A[ix].astype(C64); a[f.r0]=0; a[f.r0,0]=w.sum(); return a
def tsolve(f,K,run,S,rounds=12,sw=20,sh=3.,tau=.06,gam=.35,E=None,w=None,over=1.7,log=print,mk=None,seed=0):
    nd,md=zz(run); n=len(nd); bases=[S.base(z) for z in nd]; al=allowed(run); hist=[]
    unit=np.zeros((len(f.reps),f.M+1),C64); unit[f.r0,0]=1
    w=[None]*n if w is None else w
    for R in range(rounds):
        tl=None if w[0] is None else [np.float32(sh)*(rho(S,x)-unit) for x in w]
        nd,a,mean,E=solve(f,K,run,sw,sh=sh,E=E,tilt=tl,over=over,log=None,seed=seed+R,mk=mk); left=[]
        for k in range(n):
            T=S.pair(a[k])+bases[k]; m=T.max(); left.append(al[k]-m); p=np.exp((T-m)/tau); p/=p.sum(); g=max(gam,1/(1+R)) if w[k] is None else gam; w[k]=p if w[k] is None else (1-gam)*w[k]+gam*p
        if log: log(' round %d: left %s  loss of the mean %.3f..%.3f'%(R+1,np.round(left[::max(1,n//8)],3),min(float(x[f.r0,0].real)-m for x,m in zip(a,mean)),max(float(x[f.r0,0].real)-m for x,m in zip(a,mean))),flush=True)
    return nd,a,mean,E,w,left
if __name__=='__main__':
    K,z0,z1=sys.argv[1],float(sys.argv[2]),float(sys.argv[3]); f=Fr(n=N,na=NA); run=runs(K,z0,z1)[0]; S=Sup(f,K); nd,a,mean,E,w,left=tsolve(f,K,run,S,int(sys.argv[4]),int(sys.argv[5]),float(sys.argv[6]),float(sys.argv[7]),float(sys.argv[8]))
    v=[max(float((np.asarray(get(f,K,z)[o])-f.ev(x,np.array(OF[o])+[.013,.029])).max()) for o in range(4)) for z,x in zip(nd,a)]; print('violations',np.round(v,3))
