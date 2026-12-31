"""ops.py : arithmetic operations of one application of hw_model + arc_ends (both ends), counted on the formulas of crit6.check with the common subexpressions named. Operations between numbers of the table (per disk and box) or of the distance cell alone are free (T), those with the hints of h count."""
N=dict(m=0,a=0)
class V:
    def __init__(s,t): s.t=t                       # t: set of sources among 'T' (table), 'R' (distance), 'H' (hints)
    def op(a,b,k):
        t=a.t|(b.t if isinstance(b,V) else set())
        if t not in ({'T'},{'R'},set()): N[k]+=1
        return V(t)
    __add__=__radd__=__sub__=__rsub__=lambda a,b:a.op(b,'a')
    __mul__=__rmul__=lambda a,b:a.op(b,'m')
    def __abs__(s): return s
Rb,Rx,Ry,Rxx,Ryy,Rxy,qb,qx,qy,B1,B2,G0,Gx,Gy,Gxx,Gyy,Gxy,T0,Rp,eR,KR0,QE,RpE=[V({'T'}) for _ in range(23)]   # G..: (R^2 - q^2)/2 as a polynomial; QE = eq (..)
r,p,rr,pp,prr=[V({'R'}) for _ in range(5)]; hb,hx,hy,hz,hxx,hyy,hzz,hxy,hxz,hyz,c,s,d,sp=[V({'H'}) for _ in range(14)]
rc=r*c; rs=r*s; S=Rb*rs; W=Rb*rc; Rc=Rb*c; pRs=p*(Rb*s); pc=p*c; X=rs*Rx+W*hx; Y=rs*Ry+W*hy                       # X = r s Rx + r R c hx ...
E=[rr+G0-W,Gx-rc*Rx+S*hx,Gy-rc*Ry+S*hy,prr-p*Rc+S*hz,Gxx-rc*Rxx+S*hxx+hx*(rs*Rx+X)*.5,Gyy-rc*Ryy+S*hyy+hy*(rs*Ry+Y)*.5,pp+hz*(pRs+W*hz*.5)+S*hzz,Gxy-rc*Rxy+S*hxy+hy*X+hx*(rs*Ry),pRs*hx-pc*Rx+hz*X+S*hxz,pRs*hy-pc*Ry+hz*Y+S*hyz]
e=sum(E); print('residuals',dict(N)); A1=hx+hy+hz; A2=hxx+hyy+hzz+hxy+hxz+hyz; h1=A1+2*A2; h2=2*A2; rp=V({'R'}); P0=rp*Rp; P1=p*Rp+rp*B1; P2=2*p*B1+rp*B2; q=h1*h1; T=T0+P0*h1*(sp*q+3*h2)+3*(P1*(q+sp*h2)+P2*(h1*sp))+3*p*B2
A=A1+A2; res=e+T+eR*(KR0+rc+p+rp*A*sp)+QE+rp*RpE; ga=(V({'R'})*V({'T'}))*(s-A-d); chk=ga*d-res; chk2=c*c+s*s; chk3=s+A-sp; print('with the inequality',dict(N))
F=[V({'T'}) for _ in range(6)]; mu=1.; H=[mu*v for v in (hb,hx,hy,hz,hxx,hyy,hzz,hxy,hxz,hyz)]; [(H[i]+f,H[i]-f) for i,f in zip((0,1,2,4,5,7),F)]; mu*d; print('both ends in cells (models of phi already in cells)',dict(N),'total',sum(N.values()),'per end',sum(N.values())/2)
