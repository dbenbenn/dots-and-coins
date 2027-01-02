"""hbrute.py x y psi z single [nt]: the pair terms at ONE point by direct quadrature over directions (formulas of tor.cpp: gg, rad, pr), Cartesian x, y; prints Fp(x,w), Fp(x-w,-w), Fp(x,x-w) and H (single: the first)"""
import sys,numpy as np
H=__file__.rsplit('/',2)[0]; S3=3**.5
q=np.load(H+'/../q15.npz')['q'].reshape(-1,6)[6:9]; K=np.stack([2*q[:,3],2*q[:,3]+q[:,4],2*(q[:,3]+q[:,4]+q[:,5])],1)
ox=np.array([0,2,-2,1,-1,1,-1,3,-3,3,-3,0,0,4,-4,2,-2,2,-2.]); oy=np.array([0,0,0,1,1,-1,-1,1,1,-1,-1,2,-2,0,0,2,2,-2,-2.])
def gg(x,y,cx,cy):
    b=np.round(y/S3); x=x-b; y=y-b*S3; x=x-2*np.round(x/2); best=np.full(cx.shape,2.0)
    for k in range(19):
        a=x+ox[k]; c=y+oy[k]*S3; p=a*cx+c*cy; v=np.where(p>0,(a*a+c*c)/(2*np.where(p>0,p,1)),9.); best=np.minimum(best,v)
    return best*best
def rad(a):
    m=np.mod(a+np.pi/6,np.pi/3)-np.pi/6; Hh=1/np.cos(m)**2; return np.stack([np.maximum(0,np.minimum(Hh,1+(l+1)/36.)-(1+l/36.)) for l in range(3)],1)
def pr(g,k,h):
    s=np.zeros(len(g))
    for l in range(3):
        L=h[:,l]; b=1+l/36.; n=np.minimum(L,np.maximum(0,g-b)); m=np.minimum(L,np.maximum(0,k-b)); lo=np.minimum(n,m); hi=np.maximum(n,m)
        s+=K[l,2]*lo+K[l,1]*(hi-lo)+K[l,0]*(L-hi)
    return np.where((g<1)|(k<1),0,s)
def parts(x,y,psi,z,nt):
    t=(np.arange(nt)+.5)*2*np.pi/nt; cx,cy=np.cos(t),np.sin(t); h=rad(t); wx,wy=z*np.cos(psi),z*np.sin(psi); c=-.5*1e4*2*np.pi/nt
    g=gg(x,y,cx,cy); g2=gg(x-wx,y-wy,cx,cy); gw=gg(wx,wy,cx,cy); gm=gg(-wx,-wy,cx,cy)
    return c*pr(g,gw,h).sum(),c*pr(g2,gm,h).sum(),c*pr(g,g2,h).sum()
if __name__=='__main__':
    a=sys.argv; x,y,psi,z=map(float,a[1:5]); single=a[5]=='1'; nt=int(a[6]) if len(a)>6 else 2000000
    for n in (nt//4,nt//2,nt):
        p=parts(x,y,psi,z,n); print('nt %d  Fp(x,w) %.5f  Fp(x-w,-w) %.5f  Fp(x,x-w) %.5f  H %.5f'%(n,*p,p[0] if single else sum(p)))
