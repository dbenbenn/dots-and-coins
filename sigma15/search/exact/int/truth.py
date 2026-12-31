"""truth.py r f n nu bin band : true digits of N at three distances of the cell by brute force (fine grid of rotations, directions, levels) against the strings of ckpair.region: |a - chord| <= dl_i + dl_(i-1) + rs_i"""
import sys; sys.argv=[sys.argv[0]]+sys.argv[1:]; from ckpair import *
def truth(B,r,n,lo,hi,M=int(os.environ.get("GM","24")),NU=int(os.environ.get("GU","40")),NV=int(os.environ.get("GV","12"))):
    t=2*np.pi*(np.arange(n*M)+.5)/(n*M); X=np.stack([r*np.cos(t),r*np.sin(t)],1); s3=3**.5; j=np.round(X[:,1]/s3)      # distance to nearest lattice point of X - y: covered if some lattice point l with |X + l - y| <= |y|
    a=np.zeros(n)
    for iu in range(NU):
        u=2*np.pi*(B.uc+B.uh*(2*(iu+.5)/NU-1))/ck.NA
        for iv in range(NV):
            q=math.sqrt(lo+(hi-lo)*(iv+.5)/NV); P=X-q*np.array([math.cos(u),math.sin(u)]); d=np.full(len(P),9.)
            jj=np.floor(P[:,1]/s3)
            for dj in (0,1):
                y=P[:,1]-(jj+dj)*s3; x=P[:,0]-((jj+dj)%2); x=x-2*np.round(x/2); d=np.minimum(d,x*x+y*y)
            a+=(d>q*q).reshape(n,M).mean(1)
    return a/NU/NV
if __name__=='__main__':
    r,f,n,nu,b,l=float(sys.argv[1]),float(sys.argv[2]),*map(int,sys.argv[3:7]); c=cell(r,f*h0(r)); C=ck.Cell(*c); u0,u1=ck.NA//12*b//nu,ck.NA//12*(b+1)//nu; lo,hi=1+l/36,1+(l+1)/36; B=ck.Box((u0+u1)//2,(u1-u0)//2,lo,hi); St=region(B,C,n)
    m0,m1,dl,rs=[np.array(v)/St.T for v in (St.m0,St.m1,St.dl,St.rs)]; tol=dl+np.roll(dl,1)+rs
    for p in (0,.5,1):
        a=truth(B,c[0]+p*(c[1]-c[0]),n,lo,hi); e=abs(a-((1-p)*m0+p*m1))-tol; k=int(e.argmax()); print(sys.argv[1:],'p',p,'max excess %.4f at tile %d: true %.3f string %.3f tol %.3f'%(e[k],k,a[k],(1-p)*m0[k]+p*m1[k],tol[k]),'mean excess %.4f'%(abs(a.mean()-((1-p)*m0+p*m1).mean())-rs.mean()))
