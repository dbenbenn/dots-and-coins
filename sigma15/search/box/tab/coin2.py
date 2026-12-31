"""coin2.py : the pair term at coincidence (r = s, angle 0), exactly: -sum (K_DD E[D] + K_NN E[N]) over the bands (D D = D, N N = N, D N = 0), next to the cap (its N part), and the mean number of ends of arcs per angle that decides how fast it decays"""
import sys; sys.path[:0]=['box/tab']; from gram2 import *
for r in (.5,1,2,3.4641,4,8,12.17,16,20.1,30,40,50.1):
    Z=Strings([(r,r+1e-7)],1024,16,1,0,P=1,DM=5); dd=nn=ends=0.; q=2.**-Z.Q
    for b in range(Z.nu):
        for x,(t,l) in enumerate(Z.sl[b]):
            m=np.asarray(Z.m[0,Z.of[b]+x,0]).astype(float)*q; w=Z.W[b][x]; e=m.mean()*(KM[l,t,t]); tv=np.abs(np.diff(np.r_[m,m[0]])).sum()/2/np.pi; ends+=w*abs(KM[l,t,t])*tv
            if t: nn-=w*e
            else: dd-=w*e
    print('r = %-7g D part %6.2f, N part %5.2f, sum %6.2f; weighted ends per radian %.2f'%(r,dd,nn,dd+nn,ends),flush=True)
