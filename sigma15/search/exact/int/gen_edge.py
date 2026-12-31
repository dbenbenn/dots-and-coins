"""gen_edge.py : pieces cut by the hexagon (NumEdgeS.lean / NumEdge.lean): box, box of the directions, areas and hints for edgeChk; box of the directions for unitChk.
Floating point only to guess; everything that decides is integer arithmetic, the same as in Lean.

  edgeL(uc, uh, la, ld)  -> Edge or None (refused; the reason is in edgeL.why)
      e.b, e.bM: Piece with Yx, Yy, q (lists in the order of ck.MON), a1, a2, eY, q2, eq as ck.Box;  e.v0, e.v1: area * sqrt 3 * 2^40;  e.H: hints
      e.args() = (b, bM, 'uc uh la ld v0 v1', H) as Lean terms, for `edgeChk tab b bM uc uh la ld v0 v1 H`
  unitL(uc, uh)          -> Piece for unitChk tab bM uc uh
"""
import sys,math; sys.path[:0]=['exact/int']; import ck, numpy as np
from numpy.polynomial import chebyshev as Ch, polynomial as Po
M=1<<3360; LW=160; LANE=(0,7,8,10,14,15,16,17,18,20); O=1<<28; U=1<<40; U2=1<<80; STEP=ck.STEP; NA=ck.NA; ROUND=lambda x:math.floor(x+.5)
def pk(p): return sum(int(c)<<(LW*k) for c,k in zip(p,LANE))%M
class Piece:
    """box from coefficients at 1, x, y, x^2, x y, y^2 (scale 2^28)"""
    def __init__(B,X,Y,Q,eY=1,eq=1):
        f=lambda c:[c[0],c[1],c[2],0,c[3],c[4],c[5],0,0,0]; B.Yx,B.Yy,B.q=f(X),f(Y),f(Q); B.eY,B.eq=eY,eq
        B.a1=sum(abs(p[i]) for p in (B.Yx,B.Yy) for i in (1,2)); B.a2=sum(abs(p[i]) for p in (B.Yx,B.Yy) for i in (4,5,6)); B.q2=sum(abs(B.q[i]) for i in (4,5,6))
    def small(B): return B.a1<=1<<27 and B.a2<=1<<26 and B.eY<=1<<24 and B.q2<=1<<26 and B.eq<=1<<24
    def lean(B): return f'⟨{pk(B.Yx):#x}, {pk(B.Yy):#x}, {pk([-v for v in B.Yx]):#x}, {pk([-v for v in B.Yy]):#x}, {B.a1}, {B.a2}, {B.eY}, {pk(B.q):#x}, {B.q2}, {B.eq}⟩'
def intL(v): return f'.ofNat {v}' if v>=0 else f'.negSucc {-v-1}'
class Edge:
    def args(e): h=e.H; return e.b.lean(),e.bM.lean(),f'{e.uc} {e.uh} {e.la} {e.ld} {e.v0} {e.v1}',f"⟨{', '.join(str(h[k]) for k in ('k','c','m0','m1','et','ex','exM'))}, [{', '.join(intL(v) for v in h['nu'])}]⟩"
# ---- polynomials with integer coefficients: lists, and lists of lists (outer index: power of y) ------------------------------------
def add(a,b): return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))]
def sm(c,a): return [c*v for v in a]
def mul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]+=x*y
    return r+[0]
def chG(l,ad,s,z):
    if not l: return []
    c=chG(l[1:],ad,s,z); n=len(l); f=lambda a,b:[ad(a[i],b[i]) if i<len(a) and i<len(b) else (a[i] if i<len(a) else b[i]) for i in range(max(len(a),len(b)))]
    return f([s(1<<n,l[0])],f([z]+c,f(c[1:],[z,c[0] if c else z])))
def bd1(p): return (sum(abs(v) for v in chG(p,lambda a,b:a+b,lambda c,a:c*a,0))>>len(p))+1
def addR(a,b): return [add(a[i] if i<len(a) else [],b[i] if i<len(b) else []) for i in range(max(len(a),len(b)))]
def smR(c,a): return [sm(c,r) for r in a]
def mulR(a,b):
    r=[[] for _ in range(len(a)+len(b)-1)]
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]=add(r[i+j],mul(x,y))
    return r+[[]]
def bd2(p): return (sum(bd1(r) for r in chG(p,add,sm,[]))>>len(p))+1
def cdiv(a,b): return -((-a)//b)
# ---- the parts of the check --------------------------------------------------------------------------------------------------------
def rows(p): return [[p[0],p[1],p[4]],[p[2],p[5]],[p[6]]]
def low(p): return p[0]-sum(abs(v) for v in p[1:])
def qerr(p,sig,dn,m1,et):
    A=bd2(addR(smR(dn<<24,mulR(rows(p),rows(p))),smR(-1,sig))); return cdiv((A+2*dn*m1*et)<<56,dn*U2*(low(p)+O))
def perr(X,Y,V,P,sig,dn,m0,m1,et):
    A=bd2(addR(smR(dn<<24,mulR(mulR(rows(X),rows(X)),[P])),smR(-U2,sig))); ex=cdiv(A<<56,((U2+m0*m0)*low(X)+U2*O)*dn*U2); I=ex*m1+bd2(addR(smR(U,rows(Y)),smR(-1,mulR(rows(X),[V]))))
    s=ex*ex*U2+I*I; E=math.isqrt(s//U2); E+=E*E*U2<s; return ex,E+et//1024+1
def atE(k,uh): return (abs(15*k*U2*U2+3*k**5-5*k**3*U2-15*uh*STEP*U2*U2)+3*k**7//U2)//(15*U2*U2)+uh+2
def trig(a): t=2*math.pi*a/NA; return ROUND(math.cos(t)*O),ROUND(math.sin(t)*O)
def tnU(a): c,s=trig(a); return ((s+1)<<39)//(c-1)+1
def tnD(a): c,s=trig(a); return (max(s-1,0)<<39)//(c+1)
def area(uc,uh,la,ld):
    lo=ld*tnD(uc+uh)-ld*tnU(uc-uh)-la*uh*(STEP+1); hi=ld*tnU(uc+uh)-la*uh*(STEP-1)-ld*tnD(uc-uh); return max(0,lo//ld),max(0,cdiv(hi,ld))
_N=24; _t=np.cos(np.pi*(np.arange(_N)+.5)/_N); _X,_Y=np.meshgrid(_t,_t); _B=[_X**0,_X,_Y,2*_X*_X-1,_X*_Y,2*_Y*_Y-1]
def fit(f):
    k=[(f*t).mean()*m for t,m in zip(_B,(1,2,2,2,4,2))]; return [ROUND(v*O) for v in (k[0]-k[3]-k[5],k[1],k[2],2*k[3],k[4],2*k[5])]
def solve(uc,uh,L,N=64):
    """tan u at the Chebyshev points x"""
    a,b=2*math.pi*(uc-uh)/NA,2*math.pi*(uc+uh)/NA; m=(a+b)/2; tm=math.tan(m); F=lambda t:np.tan(t)*(1+tm*tm)/(1-tm*np.tan(t))-L*t       # F(m + t) - F(m)
    A,B=F(a-m),F(b-m); x=np.cos(np.pi*(np.arange(N)+.5)/N); z=(A+B)/2+x*(B-A)/2; lo=np.full(N,a-m); hi=np.full(N,b-m)
    for _ in range(60): c=(lo+hi)/2; g=F(c)<z; lo=np.where(g,c,lo); hi=np.where(g,hi,c)
    t=np.tan((lo+hi)/2); return x,t*(1+tm*tm)/(1-tm*t),tm,(B-A)/2
def tangent(uc,uh,la,ld,n):
    """V, P, hints; or a reason"""
    L=la/ld; x,dt,tm,hf=solve(uc,uh,L); c,s=trig(uc); T=(s<<40)//c; nu=[ROUND(v*U) for v in Ch.cheb2poly(Ch.chebfit(x,dt,n))]; nu[0]+=ROUND((tm-T/U)*U) if abs(tm*U-T)<1<<20 else 0
    V=add([T],nu); P=add([U2],mul(V,V)); k=ROUND(math.tan(2*math.pi*uh/NA)*U); p,q=sum(V),sum(v if i%2==0 else -v for i,v in enumerate(V))
    if not (k<=T and 3*k<=2*U and 3*T<=2*U): return 'half width'
    E=max(abs(p*(U2-T*k)-(T+k)*U2)//(U2-T*k),abs(q*(U2+T*k)-(T-k)*U2)//(U2+T*k))+8193+atE(k,uh); r=sum(abs(v) for v in V[1:])
    m0,m1=min(q-2*E,V[0]-r),max(p+2*E,V[0]+r)
    if m0<=0 or 3*m1>2*U: return 'range'
    wl,wh=ld*(U2+m0*m0)-la*U2,ld*(U2+m1*m1)-la*U2
    if wl<=0: return 'corner'
    der=[i*v for i,v in enumerate(V)][1:]; cc=ROUND(hf*U); R=add(mul(der,add(sm(ld,P),[-la*U2])),sm(-cc*ld,P))
    return V,P,dict(k=k,c=cc,m0=m0,m1=m1,et=cdiv((U2+m1*m1)*(bd1(R)+wh*E),U2*wl),nu=nu)
def tanpoly(x,V): return Po.polyval(x,[v/U for v in V])
def edge1(uc,uh,la,ld,n):
    r=tangent(uc,uh,la,ld,n)
    if isinstance(r,str): return r
    V,P,H=r; L=la/ld; v=tanpoly(_X,V); s=(L*(1-_Y)+(1+v*v)*(1+_Y))/2; X=np.sqrt(s/(1+v*v)); c=1/np.sqrt(1+v*v); e=Edge(); e.uc,e.uh,e.la,e.ld,e.n=uc,uh,la,ld,n; m0,m1,et=H['m0'],H['m1'],H['et']
    e.b=Piece(fit(X),fit(X*v),fit(np.sqrt(s))); e.bM=Piece(fit(c),fit(c*v),[O,0,0,0,0,0],eq=0); sig=[add(sm(ld,P),[la*U2]),add(sm(ld,P),[-la*U2])]
    for i in (2,4,5):                                                                                                                     # rounding noise in y
        for p in (e.bM.Yx,e.bM.Yy): p[(0,1,2,4,5,6)[i]]=0
    e.b.eq=qerr(e.b.q,sig,2*ld,m1,et); H['ex'],e.b.eY=perr(e.b.Yx,e.b.Yy,V,P,sig,2*ld,m0,m1,et); H['exM'],e.bM.eY=perr(e.bM.Yx,e.bM.Yy,V,P,[[U2]],1,m0,m1,et)
    e.v0,e.v1=area(uc,uh,la,ld); e.H=H
    return e if e.b.small() and e.bM.small() else 'too large: eY %.2e'%(e.b.eY/O)
RATIO=4.1
def edgeL(uc,uh,la,ld,degs=(3,4,5,6,7,8,9,10,12)):
    """the smallest degree of V whose error is within 5 % of the best; None if refused"""
    edgeL.why=''; assert 1<=uh<=uc and uc+uh<=256 and 1<=ld<=la
    w=lambda a:1/math.cos(2*math.pi*a/NA)**2-la/ld
    if w(uc-uh)<=0: edgeL.why='corner'; return None
    if w(uc+uh)>RATIO*w(uc-uh): edgeL.why='width varies by %.2f'%(w(uc+uh)/w(uc-uh)); return None
    R=[edge1(uc,uh,la,ld,n) for n in degs]; G=[e for e in R if isinstance(e,Edge)]
    if not G: edgeL.why=R[-1]; return None
    m=min(e.b.eY for e in G); return next(e for e in G if e.b.eY<=1.05*m)
def unitL(uc,uh):
    c,s=trig(uc); th=(uh*STEP+2048)//4096; D=1<<57; r=lambda a,b:(2*a+b)//(2*b); x=[c,r(s*2*th,1<<29),r(c*th*th,D)]; y=[s,r(c*2*th,1<<29),r(s*th*th,D)]; L,Q=th<<29,th*th
    dv=lambda c,d,z:abs(c*D-D*z[0])+abs(d*L-D*z[1])+abs(c*Q-D*z[2]); R,I=dv(c,s,x),dv(s,c,y); Z=3*D+Q*th//3+1+Q*Q//(1<<31)+1; t=R*R+I*I; E=math.isqrt(t); E+=E*E<t
    return Piece([x[0],-x[1],0,-x[2],0,0],[y[0],y[1],0,-y[2],0,0],[O,0,0,0,0,0],eY=cdiv(Z+E,D),eq=0)
def true_err(e,N=41):
    """largest errors on a grid: (point, distance, directions), units 2^-28"""
    L=e.la/e.ld; x,dt,tm,_=solve(e.uc,e.uh,L,N); v=dt+tm; y=np.cos(np.pi*np.arange(N)/(N-1)); X,Y=np.meshgrid(x,y); v=v[None,:]; s=(L*(1-Y)+(1+v*v)*(1+Y))/2; c=1/np.sqrt(1+v*v); q=np.sqrt(s)
    ev=lambda p:(p[0]+p[1]*X+p[2]*Y+p[4]*X*X+p[5]*X*Y+p[6]*Y*Y)
    return max(np.hypot(q*c*O-ev(e.b.Yx),q*c*v*O-ev(e.b.Yy)).ravel()),abs(q*O-ev(e.b.q)).max(),np.hypot(c*O-ev(e.bM.Yx),c*v*O-ev(e.bM.Yy)).max()
if __name__=='__main__':
    print('directions, level: degree of V, hints; errors in units 2^-28: bound / true')
    for ld in (36,72,144):
        for j in range(0,ld//3,max(1,ld//18)):
            la=ld+j; u0=math.acos(math.sqrt(ld/la))*NA/2/math.pi
            for uh in (1,2,4,8,16):
                for uc in sorted({math.ceil(u0)+uh+d for d in (0,1,2,4,8,16,32,64,128)}|{256-uh}):
                    if uc-uh<u0 or uc+uh>256 or uh>uc: continue
                    e=edgeL(uc,uh,la,ld)
                    if e is None: print(uc,uh,la,ld,'refused:',edgeL.why); continue
                    t=true_err(e); print(uc,uh,la,ld,'deg %d  eY %d / %d = %.2f  eq %d / %d = %.2f  eM %d / %d'%(e.n,e.b.eY,t[0],e.b.eY/t[0],e.b.eq,t[1],e.b.eq/t[1],e.bM.eY,t[2]),'width %.1f'%((1/math.cos(2*math.pi*(uc+uh)/NA)**2-la/ld)/(1/math.cos(2*math.pi*(uc-uh)/NA)**2-la/ld)))
