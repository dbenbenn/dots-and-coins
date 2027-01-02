"""fit.py: majorants with spectrum |q| <= Q of s, b from F_Na_Nb.npz (midpoint grid of [0,1]^2 in PQ), by Douglas-Rachford.
waves cos(pi m x1) cos(pi n x2), m = n mod 2, 3 m^2 + n^2 = 12 |q|^2 =: N; symmetric under the group of 12 (orbits of waves tied)"""
import numpy as np,scipy.fft as F,sys,time
class Sp:
    def __init__(s,Na,Nb,Q):
        s.Na,s.Nb,s.Q=Na,Nb,Q; M=int(2*Q)+1; K=int(12**.5*Q)+1; s.M,s.K=M+1,K+1; m=np.arange(M+1)[:,None]; n=np.arange(K+1)[None]; N=3*m*m+n*n; ok=((m+n)%2==0)&(N<=12*Q*Q); s.N=np.where(ok,N,-1)
        # orbit id: (m,n) -> k=(n-m)/2 ; orbit of (m,k): (m,m+2k),(m+k,|k-m|),(k,2m+k); canonical form with m>=k>=0 : take (m,n), rotate
        def can(m,n):
            c=[(m,n),(abs(m+n)//2,abs(3*m-n)//2),(abs(m-n)//2,(3*m+n)//2)]; return max(c)
        s.ids={}; s.id=np.full(N.shape,-1); s.wt=np.zeros(N.shape)
        for i in range(M+1):
            for j in range(K+1):
                if ok[i,j]: c=can(i,j); s.id[i,j]=s.ids.setdefault(c,len(s.ids)); s.wt[i,j]=(1 if i else .5)*(1 if j else .5)*(1)  # C_mn has mean square (1/2 or 1)(1/2 or 1)
        s.sel=ok; s.no=len(s.ids); s.oN=np.zeros(s.no,int); s.oN[s.id[ok]]=N[ok]; s.can=sorted(s.ids,key=s.ids.get)
        s.den=np.bincount(s.id[ok],(1/ (np.where(m>0,.5,1)*np.where(n>0,.5,1)*1.0)*0+(np.where(m>0,.5,1)*np.where(n>0,.5,1)))[ok]*s.mult(m,n)[ok]**2,s.no)
    def mult(s,m,n): # coefficient of C_mn in the sum of the plane waves of the orbit (12 waves e^{2 pi i q x}, q real vectors +-)
        return np.where(m>0,2,1)*np.where(n>0,2,1)*np.ones((s.M,s.K))
    def coef(s,f):   # f -> orbit coefficients a: projection = sum_o a_o sum_{(m,n) in o} mult*C_mn
        c=F.dctn(f,type=2,workers=2)[:s.M,:s.K]/(4*s.Na*s.Nb)   # = mean of f*C_mn
        m=np.arange(s.M)[:,None]; n=np.arange(s.K)[None]; mu=s.mult(m,n); return np.bincount(s.id[s.sel],(c*mu)[s.sel],s.no)/s.den
    def syn(s,a,Na=None,Nb=None):
        Na=Na or s.Na; Nb=Nb or s.Nb; m=np.arange(s.M)[:,None]; n=np.arange(s.K)[None]; A=np.zeros((Na,Nb)); A[:s.M,:s.K]=np.where(s.sel,a[s.id]*s.mult(m,n),0)
        A[1:]/=2; A[:,1:]/=2; return F.dctn(A,type=3,workers=2)
    def ser(s,a): # shells: N -> coefficient of J0
        num=np.bincount(s.id[s.sel],s.mult(np.arange(s.M)[:,None],np.arange(s.K)[None])[s.sel],s.no); N=np.unique(s.oN); return N,np.bincount(np.searchsorted(N,s.oN),a*num,len(N))
    def major(s,f,it=600,g=None,cost=None,z=None,log=0):   # min mean P (or <cost,a>), P >= f
        g=g or .02*f.std(); z=f.copy() if z is None else z
        for k in range(it):
            a=s.coef(z)
            if cost is None: a[s.ids[(0,0)]]-=g
            else: a-=g*cost
            x=s.syn(a); y=np.maximum(2*x-z,f); z+=y-x
        d=(f-x).max(); return a,x,d,z
def J0(x): return np.sqrt(2/np.pi/x)*(np.cos(x-np.pi/4)*(1-9/128/x**2)+np.sin(x-np.pi/4)*(1/8/x))
def scan(N,c,r): k=2*np.pi*np.sqrt(N[1:]/12); return c[0]+np.concatenate([J0(np.outer(q,k)).dot(c[1:]) for q in np.array_split(r,max(1,len(r)//500))])
if __name__=='__main__':
    Na,Nb=int(sys.argv[1]),int(sys.argv[2]); D=np.load('/tmp/one/F_%d_%d.npz'%(Na,Nb)); S=D['S'].astype(float); B=D['B'].astype(float); r=np.arange(56,90,.004)
    for Q in map(float,sys.argv[3].split(',')):
        P=Sp(Na,Nb,Q); f=np.random.rand(Na,Nb); a=P.coef(f); x=P.syn(a); b=P.coef(x); assert abs(a-b).max()<1e-12
        N,cS=P.ser(P.coef(S)); v=scan(N,cS,r); N,cB=P.ser(P.coef(B)); u=scan(N,cB,r); print('Q %g orbits %d shells %d; truncated: S mean %.4f sup %.4f at %.2f, S+B/2 %.4f, S+B %.4f, B %.4f'%(Q,P.no,len(N),cS[0],v.max(),r[v.argmax()],(v+u/2).max(),(v+u).max(),u.max()),flush=True)
        for it in (300,1000,3000):
            t=time.time(); aS,xS,dS,_=P.major(S,it); aB,xB,dB,_=P.major(B,it); N,cS=P.ser(aS); N,cB=P.ser(aB); cS[0]+=dS; cB[0]+=dB; v=scan(N,cS,r); u=scan(N,cB,r)
            print('  it %d: loss S %.4f (shift %.4f) B %.4f (%.4f); sup S %.4f at %.2f, S+B/2 %.4f, S+B %.4f, B %.4f  %.0fs'%(it,cS[0]-S.mean(),dS,cB[0]-B.mean(),dB,v.max(),r[v.argmax()],(v+u/2).max(),(v+u).max(),u.max(),time.time()-t),flush=True)
