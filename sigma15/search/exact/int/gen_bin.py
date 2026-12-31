"""gen_bin.py : a bin as a list of pieces with weights (NumBinS.lean / NumBin.lean, `binGeo`). Run from the folder `fifteen` (`exact/int` is on the path).

  binL(a0, a1, la, lb, ld, uh=16, slack=6, ratio=8, ey=3e-3) -> Bin or None (refused; the reason is in binL.why)
      directions [a0, a1) in table angles (256 = corner), squared distances [la / ld, lb / ld); uh: largest half width of a piece; edge pieces only with a
      width ratio <= ratio (gen_edge refuses others) and error eY <= ey of the box; if none is possible there, more is given up (at most `slack` units)
      B.m, B.mm (= m'), B.L: list of Pc (edge, uc, uh, la, lb, ld, v0, v1, w; box e.b / B, its Lean text in .lean()), B.ew, B.V0, B.V1
      B.args() = 'a0 a1 la lb ld m m'' and the list and 'ew V0 V1' as Lean terms, for `binGeo tab .. L ..`
  geo(B)  the integer check of the parts that do not concern the boxes, the same arithmetic as in Lean

Everything that decides is integer arithmetic; floating point only to choose the pieces.
"""
import sys,math; sys.path[:0]=['exact/int']; import ck,gen,gen_edge as ge
STEP,NA=ck.STEP,ck.NA; O=1<<28
def cosb(a): return ck.trig(a)[0]
def sinb(a): return ck.trig(a)[1]
def pos(x): return max(0,x)
def secD(a): return (1<<96)//(cosb(a)+1)**2
def secU(a): return (1<<96)//(cosb(a)-1)**2+1
def slpD(a): return (pos(sinb(a)-1)<<97)//(cosb(a)+1)**3
def slpU(a): return ((sinb(a)+1)<<97)//(cosb(a)-1)**3+1
def levD(l,ld): return (l<<40)//ld
def below(a,l,ld): return secU(a)<=levD(l,ld)
def lastP(l,ld,a,n,p):
    while n:
        if p<=a: return a
        if below(p,l,ld): return p
        p-=1; n-=1
    return a
def gapU(a,q,l,ld):
    if q==a: return 0
    p=lastP(l,ld,a,16,pos(q-1)); v=levD(l,ld); k,d,e,n=slpD(p),pos(secU(q)-v),pos(secD(p)-(v+1)),q-p
    return pos(d*d-e*e)//(4*k)+1 if k else d*(n*(STEP+1))//(1<<41)+1
def gapD(a,q,l,ld):
    if q==a: return 0
    p=lastP(l,ld,a,16,pos(q-1)); v=levD(l,ld); d,e=pos(secD(q)-(v+1)),pos(secU(p)-v); return pos(d*d-e*e)//(4*slpU(q))
class Pc:
    def __init__(P,edge,uc,uh,la,lb,ld):
        P.edge,P.uc,P.uh,P.la,P.lb,P.ld,P.w,P.bad=edge,uc,uh,la,lb,ld,0,None; P.H="⟨0, 0, 0, 0, 0, 0, 0, []⟩"
        if edge:
            e=ge.edgeL(uc,uh,la,ld); P.bad=ge.edgeL.why if e is None else None
            if e: P.v0,P.v1,P.b,P.bM,P.H,P.eY=e.v0,e.v1,e.b.lean(),e.bM.lean(),e.args()[3],e.b.eY
            else: P.v0,P.v1=ge.area(uc,uh,la,ld)
        else: x=(lb-la)*uh; P.v0,P.v1=x*(STEP-1)//ld,-(-x*(STEP+1)//ld); P.b=gen.regionL(uc,uh,la,lb,ld)[0]; P.bM=ge.unitL(uc,uh).lean(); P.eY=ck.Box(uc,uh,la/ld,lb/ld).eY
    def lean(P): return f"⟨{'true' if P.edge else 'false'}, {P.uc}, {P.uh}, {P.la}, {P.lb}, {P.ld}, {P.b}, {P.bM}, {P.v0}, {P.v1}, {P.H}, {P.w}⟩"
def full(p,lb,ld): return lb*(cosb(p)+1)**2<=ld<<56                 # the test of regChk
def areas(L,m,mm,a0,la,lb,ld):
    """V0, V1 and the largest area that is too much"""
    G0=gapD(a0,m,la,ld) if below(m,lb,ld) else 0; X1=gapU(m,mm,lb,ld); return sum(P.v0 for P in L)+G0-X1,sum(P.v1 for P in L)+gapU(a0,m,la,ld)-gapD(m,mm,lb,ld),X1
def loss(L,V0,V1,X1):
    """smallest ew"""
    W=sum(P.w for P in L); N=sum(pos(P.w*V1-65536*P.v0) for P in L); s=(X1*V1<<30)+16384*N*V0+16384*(65536-W)*V0*V1; return -(-s//(V0*V1))
def weights(L):
    """proportional to the areas, sum 2^16 (largest remainders)"""
    S=sum(P.v0 for P in L); r=[(65536*P.v0%S,i) for i,P in enumerate(L)]
    for P in L: P.w=65536*P.v0//S
    for _,i in sorted(r,reverse=True)[:65536-sum(P.w for P in L)]: L[i].w+=1
def split(p,q,uh):
    """[p, q) into pieces of even width at most 2 uh, uc >= uh"""
    k=-(-(q-p)//(2*uh)); h=(q-p)//2; return [(p+2*(h*i//k),p+2*(h*(i+1)//k)) for i in range(k)]
def edges(m,mm,la,ld,uh,ey):
    """edge pieces for [m, mm), from the right, each as wide as edgeL allows; None if one is refused"""
    q=mm; L=[]
    while q>m:
        h=min(uh,(q-m)//2,q//2)
        while h:
            P=Pc(True,q-h,h,la,0,ld)
            if P.bad is None and P.eY<=ey*O: break
            h-=1
        if not h: return None
        L.insert(0,P); q-=2*h
    return L
class Bin:
    def args(B): return f'{B.a0} {B.a1} {B.la} {B.lb} {B.ld} {B.m} {B.mm}','['+', '.join(P.lean() for P in B.L)+']',f'{B.ew} {B.V0} {B.V1}'
def binL(a0,a1,la,lb,ld,uh=16,slack=6,ratio=8,ey=3e-3):
    r=ge.RATIO; ge.RATIO=ratio
    try: return bin1(a0,a1,la,lb,ld,uh,slack,ey)
    finally: ge.RATIO=r
def bin1(a0,a1,la,lb,ld,uh,slack,ey):
    """tries m from the crossing on (at most `slack` more units given up), m' = first direction with the whole width (+ 1 for the parity); keeps the smallest loss"""
    binL.why=''; best=None; assert 0<=a0<a1<=256 and 1<=ld<=la<lb and 3*lb<=4*ld
    t=next((p for p in range(a0,a1+1) if 3*lb<4*ld and full(p,lb,ld)),a1); c=next((p for p in range(a0,a1+1) if secD(p)*ld>la<<40),a1)
    if c==a1: binL.why='empty'; return None
    for m in range(c,min(c+slack,a1)+1):
        for mm in ([m] if m>=t else [q for q in (t,t+1) if q<=a1 and (q-m)%2==0]):
            if (a1-mm)%2: continue
            E=edges(m,mm,la,ld,uh,ey)
            if E is None: binL.why='edge pieces refused: '+ge.edgeL.why; continue
            L=E+[Pc(False,(p+q)//2,(q-p)//2,la,lb,ld) for p,q in split(mm,a1,uh) if q>p]
            if not L: continue
            B=Bin(); B.a0,B.a1,B.la,B.lb,B.ld,B.m,B.mm,B.L=a0,a1,la,lb,ld,m,mm,L; B.V0,B.V1,X1=areas(L,m,mm,a0,la,lb,ld)
            if B.V0<1: binL.why='area'; continue
            weights(L); B.ew=loss(L,B.V0,B.V1,X1)
            if best is None or B.ew<best.ew: best=B
    if best is None and not binL.why: binL.why='parity'
    return best
def geo(B):
    p=B.m; ok=B.a0<=B.m<=B.mm<=B.a1<=256 and 1<=B.ld<=B.la<=B.lb and 3*B.lb<=4*B.ld
    for P in B.L: ok&=P.uc==p+P.uh and P.la==B.la and P.ld==B.ld and (P.uc+P.uh<=B.mm if P.edge else P.lb==B.lb and B.mm<=p); p=P.uc+P.uh
    V0,V1,X1=areas(B.L,B.m,B.mm,B.a0,B.la,B.lb,B.ld); return ok and p==B.a1 and 1<=B.V0<=V0 and V1<=B.V1 and sum(P.w for P in B.L)<=65536 and loss(B.L,B.V0,B.V1,X1)<=B.ew
def true_area(B):
    """area in the same unit, by the closed formula"""
    f=lambda l:(lambda c:(lambda F:F(B.a1)-F(max(B.a0,min(B.a1,c))))(lambda a:math.tan(2*math.pi*a/NA)-l*2*math.pi*a/NA))(math.acos(1/math.sqrt(l))*NA/2/math.pi); return (f(B.la/B.ld)-f(B.lb/B.ld))*2**39
if __name__=='__main__':
    import collections; print("a0 a1 la lb ld | m m' | pieces | loss ew / 2^30 | V1 / V0 - 1")
    for ld,n in ((36,32),(36,64),(72,32)):
        for l in range(ld//3):
            for a0 in range(0,256,n):
                B=binL(a0,a0+n,ld+l,ld+l+1,ld)
                if B is None:
                    if binL.why!='empty': print(a0,a0+n,ld+l,ld+l+1,ld,'refused:',binL.why)
                    continue
                assert geo(B); A=true_area(B); assert B.V0<=A<=B.V1,(B.V0,A,B.V1)
                if any(P.edge for P in B.L): print(a0,a0+n,ld+l,ld+l+1,ld,'|',B.m,B.mm,'|',' '.join(f"{'e' if P.edge else 'f'}{2*P.uh}" for P in B.L),'| %.5f | %.1e'%(B.ew/2**30,B.V1/B.V0-1),'| area %.3f'%(A/2**39/(n*2*math.pi/NA/ld)),'eY %.1e'%(max(P.eY for P in B.L)/O))
