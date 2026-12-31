"""gen_bin2.py : a bin as an exact union of pieces: columns of directions [p, q) (even table angles), each a stack of levels from la up; pieces: kind 0 full, 1 up to the edge of the hexagon
(gen_edge), 2 blob = everything in the bin in this column between two levels, of which only a small box and the area are known. Nothing is given up; the weights are the areas.
  bin2(a0, a1, l, ld, sr, uh, ey) -> B with B.L (pieces P: kind, uc, uh, la, lb, ld, v0, v1, w), B.ew, B.V0, B.V1; None if the bin is empty (then area <= bin2.v)
  sr: number of full pieces on top of each other; uh: largest half width; ey: largest error of the box of a piece of kind 1"""
import sys,math; sys.path[:0]=['exact/int']; import ck,gen_bin as g,gen_edge as ge
O=1<<28; STEP=ck.STEP; FN=4096          # finer levels: denominators ld FN
class P2:
    def __init__(P,kind,p,q,la,lb,ld): P.kind,P.uc,P.uh,P.la,P.lb,P.ld=kind,(p+q)//2,(q-p)//2,la,lb,ld; P.w=0; P.edge=kind==1
def blobbox(P,unit):
    """constant polynomials; eY = half the difference of the radii + arc"""
    r0,r1=(1.,1.) if unit else (math.sqrt(P.la/P.ld),math.sqrt(P.top)); a=2*math.pi*P.uc/ck.NA; r=(r0+r1)/2; e=math.hypot((r1-r0)/2,r1*2*math.pi*P.uh/ck.NA); f=lambda v:[round(v*O),0,0,0,0,0]
    return ge.Piece(f(r*math.cos(a)),f(r*math.sin(a)),f(r),int(e*O)+4,int((r1-r0)/2*O)+4)
def boxes(P):
    if P.kind==2: return blobbox(P,0),blobbox(P,1)
    if P.kind==0: return ck.Box(P.uc,P.uh,P.la/P.ld,P.lb/P.ld),ge.unitL(P.uc,P.uh)
    r=ge.RATIO; ge.RATIO=8; e=ge.edgeL(P.uc,P.uh,P.la,P.ld); ge.RATIO=r; return e.b,e.bM
lev=lambda p:g.secD(p)/2**40
def edge(p,q,la,ld,ey):
    P=P2(1,p,q,la,0,ld); e=ge.edgeL(P.uc,P.uh,la,ld)
    if e is None or e.b.eY>ey*O: return None
    P.v0,P.v1=e.v0,e.v1; return P
def fulls(p,q,la,lb,ld,sr):
    R=[]; c=[la+(lb-la)*i//sr for i in range(sr+1)]
    for a,b in zip(c,c[1:]):
        if b>a: P=P2(0,p,q,a,b,ld); x=(b-a)*P.uh; P.v0,P.v1=x*(STEP-1)//ld,-(-x*(STEP+1)//ld); R.append(P)
    return R
def tanb(p): c,s=ck.trig(p); return ((s-1)<<40)//(c+1),((s+1)<<40)//(c-1)+1        # tan in units 2^-40, from below and above
def above(p,q,l,ld):
    """2^40 sqrt 3 area of {level > l / ld} between the directions p < q, edge above the level from p on: (tan q - tan p - l (q - p)) / 2"""
    a,b=tanb(p),tanb(q); d=(q-p)*l; return max(0,(b[0]-a[1]-(-(-d*(STEP+1)//ld)))//2),-(-(b[1]-a[0]-d*(STEP-1)//ld)//2)
def ar(p,q,l,ld): return above(p,q,l,ld) if g.secD(p)*ld>=l<<40 else (max(0,g.gapD(p,q,l,ld)),g.gapU(p,q,l,ld))
def blob(p,q,la,lb,ld): P=P2(2,p,q,la,lb,ld); P.top=min(lb/ld,g.secU(q)/2**40); x,y=ar(p,q,la,ld),ar(p,q,lb,ld); P.v0=max(0,x[0]-y[1]); P.v1=x[1]-y[0]; return P
class B2: pass
def bin2(a0,a1,l,ld,sr=1,uh=4,ey=3e-4,thick=.25):
    rt=ge.RATIO; ge.RATIO=8; B=B2(); L=B.L=[]; ld*=FN; la,lb=ld+l*FN,ld+(l+1)*FN; q=a1
    while q>a0 and not g.below(q,la,ld):
        if g.full(q-2,lb,ld):
            h=min(uh,(q-a0)//2)
            while not g.full(q-2*h,lb,ld): h-=1
            L+=fulls(q-2*h,q,la,lb,ld,sr); q-=2*h; continue
        p=q-2; lx=int(lev(p)*ld)-1                            # full below lx
        if not g.below(q,lb,ld): L+=fulls(p,q,la,lx,ld,1 if sr==1 else max(1,round(sr*(lx-la)/(lb-la))))if lx>la else []; L.append(blob(p,q,max(lx,la),lb,ld)); q=p; continue
        ok=None
        for h in range(min(uh,(q-a0)//2),0,-1):
            p=q-2*h; lx=int(lev(p)*ld)-1
            for i in range(sr-1,-1,-1):                        # full rows below the piece at the edge
                lo=la+(lb-la)*i//sr
                if i and lo>lx-(lb-la)*thick/sr: continue
                P=edge(p,q,lo,ld,ey)
                if P: ok=(fulls(p,q,la,lo,ld,i) if i else [])+[P]; break
            if ok: break
        if ok: L+=ok; q=p; continue
        p=q-2; lx=max(la,int(lev(p)*ld)-1); L+=(fulls(p,q,la,lx,ld,1) if lx>la else [])+[blob(p,q,lx,lb,ld)]; q=p
    ge.RATIO=rt; B.V0,B.V1=sum(P.v0 for P in L),sum(P.v1 for P in L)
    if not L or B.V0<=0: bin2.v=B.V1; return None
    g.weights(L); W=1<<16; B.L=[P for P in L if P.w]; B.L=L if len(B.L)==len(L) else B.L
    e=sum(max((P.v1*W-P.w*B.V0)/(B.V0*W),(P.w*B.V1-P.v0*W)/(B.V1*W),0) for P in L); B.ew=int(e*2**30)+1; B.eta=max(max((P.v1*W-P.w*B.V0)/B.V0,(P.w*B.V1-P.v0*W)/B.V1)/P.w for P in B.L) if B.L is L else 1; return B
