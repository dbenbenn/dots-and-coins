"""valid.py: for sets that no rotated copy covers, every valid q must give G <= 0: maximize G over q for ONE such set. Dense clusters: 100 points in a window."""
import lp; from lp import *
rng=np.random.default_rng(5); setup(65536)
for n,w in ((40,3.),(60,2.5),(60,5.)):
    A,b=validity(n) if n<=60 else (None,None)
    if A is None:
        A=[];b=[]; MN=[(M,N) for M in range(1,n) for N in sorted(set(list(range(0,min(M,12)+1))+list(range(0,M+1,5))+[M]))]
        for l,(t,s,_) in enumerate(lp.LV):
            if t=='m': continue
            for M,N in (MN if t=='hi' else [(0,N) for N in range(1,n)]):
                r=np.zeros(len(lp.LV)*6); r[6*l:6*l+6]=[1,M,N,M*M,M*N,N*N]; A.append(r); b.append(1. if t=='hi' and N>=1 else 0.)
        A=np.array(A); b=np.array(b)
    X=rng.uniform(0,w,(1,n,2)); F=feat(X); a,u=samples(65536); D=F.shape[1]
    # fraction of (rotation, direction) with no partner at the unit circle, for the first point: > 0 means that some shift is still good
    W=np.zeros((1,65536),np.float32)
    free=lp.lib; Z=feat(X,1)[0].reshape(-1,6)[:,0]; low=(Z[1:6]/1e4/np.pi/n)      # share of [N>=1] at the low levels, 1 = always
    r=linprog(-F[0],A_ub=A,b_ub=b,bounds=[(-50,50)]*D,method='highs'); print(n,w,'best G over q: %.1f'%(const(n)-r.fun),' hole condition holds in share',low.round(4))
import glob,re
for fn in sorted(glob.glob('../sigmafree/best/39_*.txt'))[:3]:
    v=[float(x) for x in re.findall(r'-?\d+\.\d+(?:e-?\d+)?',open(fn).read())]; Y=np.array(v[:78]).reshape(39,2); A,b=validity(39); F=feat(Y[None]); r=linprog(-F[0],A_ub=A,b_ub=b,bounds=[(-50,50)]*F.shape[1],method='highs'); print(fn[-30:],np.ptp(Y,0).round(2),'best G %.1f'%(const(39)-r.fun))
