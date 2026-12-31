"""crit3.py SEED : criteria for the tables (sqrt sigma, R, phi), the density (et) and boxes with a tangency (es, ee, el), compared with the sampled values.
Tables: quadratic models in (x, y) with a remainder; products drop the cubic terms into the remainder; roots, quotients and angles are guessed and checked by multiplying back. No refinement: one pass."""
import sys,numpy as np; rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 0); S3=3**.5; TAU=1e-9
G=np.linspace(-1,1,9); X,Y=np.meshgrid(G,G,indexing='ij')
class T:
    def __init__(s,c,e=0.): s.c=np.array(c,float); s.e=e      # b x y xx yy xy
    def lin(s): return abs(s.c[1:3]).sum()
    def quad(s): return abs(s.c[3:]).sum()
    def sup(s): return abs(s.c[0])+s.lin()+s.quad()
    def low(s): return s.c[0]-s.lin()-s.quad()-s.e
    def __add__(a,b): return T(a.c+b.c,a.e+b.e) if isinstance(b,T) else T(a.c+np.array([b,0,0,0,0,0]),a.e)
    def __mul__(a,b):
        if not isinstance(b,T): return T(a.c*b,a.e*abs(b))
        p,q=a.c,b.c; c=[p[0]*q[0],p[0]*q[1]+p[1]*q[0],p[0]*q[2]+p[2]*q[0],p[0]*q[3]+p[3]*q[0]+p[1]*q[1],p[0]*q[4]+p[4]*q[0]+p[2]*q[2],p[0]*q[5]+p[5]*q[0]+p[1]*q[2]+p[2]*q[1]]
        return T(c,a.lin()*b.quad()+a.quad()*b.lin()+a.quad()*b.quad()+a.e*b.sup()+b.e*a.sup()+a.e*b.e)
    def ev(s,x,y): c=s.c; return c[0]+c[1]*x+c[2]*y+c[3]*x*x+c[4]*y*y+c[5]*x*y
def rem(d): return d.sup()+d.e                                # bound of |d|
def sqrt(f):
    q0=f.c[0]**.5; d=T(np.r_[0,f.c[1:]/f.c[0]]); g=(d*.5+(d*d)*(-.125)+1.)*q0; g.e=0; return T(g.c,rem(g*g+f*(-1))/(2*g.low()-0))
def cs(u,a): c,s=np.cos(u),np.sin(u); return T([c,-s*a,0,-c*a*a/2,0,0],TAU+abs(s)*a**3/6+a**4*5/96*2),T([s,c*a,0,-s*a*a/2,0,0],TAU+abs(c)*a**3/6+a**4*5/96*2)
def sec2(u,a,C):
    t=np.tan(u); g=T([1+t*t,2*t*(1+t*t)*a,0,(1+t*t)*(1+3*t*t)*a*a,0,0]); return T(g.c,rem(g*(C*C)+(-1.))/C.low()**2)
def tables(l,u0,hu,v0,hv,b,hexa):
    C,S=cs(u0,hu); V=T([v0,0,hv,0,0,0]); sg=(V+b)*(1/36)+1. if not hexa else (sec2(u0,hu,C)+(-(1+b/36)))*V+(1+b/36)
    q=sqrt(sg); x=q*C+l.real; y=q*S+l.imag; R=sqrt(x*x+y*y); c0=complex(x.c[0],y.c[0]); e=c0/abs(c0)
    D=x*e.real+y*e.imag; N=y*e.real+x*(-e.imag); r0=D.c[0]; d1=T(np.r_[0,D.c[1:]]); f=N*(1/r0)+(N*d1)*(-1/r0**2); f.e=0
    f2=f*f; cf=T((f2*(-.5)+1.).c,(f2*(-.5)).e+f.sup()**4*5/96); sf=T(f.c,f.sup()**3/6+f.sup()**4*5/96); z=N*cf+D*sf*(-1); return sg,q,R,T(f.c,rem(z)/D.low()),c0
for far in (0,1):
    for hexa in (0,1):
        for dep in (0,1,2):
            o=[]
            while len(o)<300:
                r0=float(rng.uniform(9,40)) if far else float(10**rng.uniform(-.5,1)); nu=int(rng.choice([8,16,32])); hu=np.pi/12/nu/2**dep; u0=rng.uniform(hu,np.pi/6-hu); hv=.5/2**dep; v0=rng.uniform(hv,1-hv); b=int(rng.integers(12)); w=lambda u:np.tan(u)**2*36-b
                if hexa and not(w(u0-hu)>=0 and w(u0+hu)<=1) or not hexa and w(u0-hu)<1: continue
                L_=int((r0+3)/S3)+1; i,j=rng.integers(-2*L_,2*L_+1),rng.integers(-L_,L_+1); l=2*i+(j&1)+1j*S3*j
                if abs(l)==0 or abs(abs(l)-r0)>2.4: continue
                sg,q,R,f,c0=tables(l,u0,hu,v0,hv,b,hexa); s_=1+(b+(w(u0+hu*X) if hexa else 1)*(v0+hv*Y))/36; c=l+np.sqrt(s_)*np.exp(1j*(u0+hu*X))
                t=[abs(np.sqrt(s_)-q.ev(X,Y)).max(),abs(abs(c)-R.ev(X,Y)).max(),abs(np.angle(c/c0)-f.ev(X,Y)).max()]; p=[q.e,R.e,f.e]; o.append(t+p)
            o=np.array(o); m=lambda v:'%9.2e'%np.median(v); print('far ' if far else 'near','hex ' if hexa else 'full',dep,' sampled/proved eps q',m(o[:,0]),m(o[:,3]),' R',m(o[:,1]),m(o[:,4]),' phi',m(o[:,2]),m(o[:,5]),'max',m([o[:,5].max()]),'  del/tile(512) from phi',m(o[:,5]*512/2/np.pi),'BAD' if (o[:,:3]>o[:,3:]+1e-12).any() else '')
print('density: wid = w0 (1 + k x) +- om, et = om (2 + |k|) / (w0 - om)')
for dep in range(4):
    o=[]
    while len(o)<400:
        nu=int(rng.choice([8,16,32])); hu=np.pi/12/nu/2**dep; u0=rng.uniform(hu,np.pi/6-hu); b=int(rng.integers(12)); lo,hi=b/36,(b+1)/36; w=lambda u:np.clip(np.tan(u)**2-lo,0,hi-lo)
        if not(w(u0-hu)>=0 and np.tan(u0-hu)**2>=lo-1e-12 and np.tan(u0+hu)**2<=hi): continue
        C,_=cs(u0,hu); g=sec2(u0,hu,C); w0=g.c[0]-1-lo+g.c[3]/3*0+g.c[3]/2; w1=g.c[1]; om=g.e+abs(g.c[3])/2; k=w1/w0; et=om*(2+abs(k))/(w0-om) if om<w0 else 9
        x=np.linspace(-1,1,201); W=np.trapezoid(w(u0+hu*x),x)/2; ks=(w(u0+hu)-w(u0-hu))/2/W; o.append([abs(w(u0+hu*x)/W-1-k*x).max(),abs(w(u0+hu*x)/W-1-ks*x).max(),et,w0+om/1-W if 0 else abs(W-(g.c[0]-1-lo+g.c[3]/3))/W,g.e/W])
    o=np.array(o); print(dep,'et true for this k %s  sampled k %s  proved %s ; fails %.1f%%;  weight: true rel. error of w0 + w2/3 %s, proved %s'%(*[m(o[:,i]) for i in (0,1,2)],100*(o[:,2]>=9).mean(),m(o[:,3]),m(o[:,4])),'BAD' if (o[:,2]<o[:,0]*.999).any() else '')
