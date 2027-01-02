"""adapt.py: local polynomials of a series (used by adapt2.py)"""
from loss1 import *
def cheb(d): return np.cos(np.pi*(np.arange(d+1)+.5)/(d+1))
class Ser:
    def __init__(s,PP,Q,MM):   # PP: (2,n,n,na) values on the grid, psi=2pi(k+.5)/na
        n=PP.shape[1]; na=PP.shape[3]; c=np.fft.fft2(np.fft.rfft(PP,axis=3),axes=(1,2))/(n*n*na); f=np.fft.fftfreq(n,1/n); I,J=np.meshgrid(f,f,indexing='ij'); x,y=I/2,(J-I/2)/3**.5; sel=np.hypot(x,y)<=Q+1e-9; s.q=np.stack([x[sel],y[sel]],1); m=np.arange(MM+1); s.m=m
        s.c=c[:,sel][:,:,:MM+1]*np.exp(-1j*m*np.pi/na)*np.where(m>0,2,1)   # P = Re sum c e(q.X) e(i m psi)
    def local(s,cen,hx,ha,d):
        t=cheb(d); V=np.linalg.inv(np.vander(t,d+1,increasing=True)); out=np.zeros((len(cen),(d+1)**3*2))
        for i,(x,y,a) in enumerate(cen):
            A=s.c@np.exp(1j*np.outer(s.m,a+ha*t))   # (2,q,psi)
            ex=np.exp(2j*np.pi*np.outer(s.q[:,0],x+hx*t)); ey=np.exp(2j*np.pi*np.outer(s.q[:,1],y+hx*t))
            v=np.einsum('sqe,qa,qb->abes',A,ex,ey,optimize=True).real; v=np.einsum('ia,jb,ke,abes->ijks',V,V,V,v,optimize=True); out[i]=v.ravel()
        return out
