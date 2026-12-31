"""ckpiece.py : region of ck.py in which the singular units (crude arcs, crude lenses) are summed over K pieces of the directions (sub-boxes with their own tests)"""
import sys; sys.path[:0]=['exact/int']; import ck,math
TU,ST=ck.TU,ck.STEP
def rend(w,xj,K):
    """range of an end (a, P, k) on the piece with center xj, half width 1/K"""
    a,P,k=w; m=a*ST+4096*P[0]+4096*P[1]*xj; r=4096*(abs(P[1])/K+abs(P[2])+abs(P[3]))+k; return math.floor(m-r),math.ceil(m+r)
def crude(B,C,l,res=1):
    """ranges from tests at the table angles (res: subdivision, not used yet); None: no arc"""
    if ck.noarc(B,C,l): return None
    v={}
    for sg in (-1,1):
        h=ck.hend(B,C,l,sg)
        if h:
            k=ck.end(B,C,l,h[0],h[1],sg)
            if k is not None and k<TU//2048: v[sg]=(h[0],h[1],k)
    if len(v)==2:
        s,e=rend(v[-1],0,1),rend(v[1],0,1)
        if s[1]<=e[0]: return s+e
    f0=math.atan2(-l[1]*math.sqrt(3),-l[0]) if l!=(0,0) else 0; a0=round(f0/(2*math.pi)*ck.NA)
    def srch(d,test):
        i=1
        while i<ck.NA//4 and not test(a0+d*i): i*=2
        lo,hi=i//2,i
        while hi-lo>1:
            m=(lo+hi)//2
            if test(a0+d*m): hi=m
            else: lo=m
        return a0+d*hi
    o=[srch(d,lambda a:ck.outside(B,C,l,a) and ck.side(B,C,l,a)==d) for d in (-1,1)]; inn=[a for a in range(o[0],o[1]+1,max(1,(o[1]-o[0])//24)) if ck.inside(B,C,l,a)]
    return (o[0]*ST,inn[0]*ST,inn[-1]*ST,o[1]*ST) if inn else (o[0]*ST,o[1]*ST,o[0]*ST,o[1]*ST)
def unit(St,kd,sg,R):
    """R: list of ranges (or None: empty) over the pieces; halfway between the mean bounds"""
    K=len(R); R=[r for r in R if r]; T=St.T; pp=lambda x:max(x,0)
    if not R: return
    lo,hi=min(r[0] for r in R),max(r[3] for r in R); i0,i1=lo//T,hi//T; t=[];k=[]
    for i in range(i0,i1+1):
        g=lo if i==i0 else i*T; U=sum(pp(r[3]-g)-pp(r[0]-g) for r in R); L=sum(pp(pp(r[2]-g)-pp(r[1]-g)) for r in R); t.append((U+L)//(2*K)); e=-(-U//K)-t[-1]
        if i>i0: Uh=sum(pp(g-r[0])-pp(g-r[3]) for r in R); Lh=sum(pp(pp(g-r[1])-pp(g-r[2])) for r in R); h=t[0]-t[-1]; e=max(e,-(-Uh//K)-h,h-Lh//K)
        k.append(e)
    St.dep(kd,sg,i0,t,t,k,k[0])
def region(B,C,n,K,uc,uh,lo,hi):
    St=ck.Str_(n); F=[l for l in ck.annulus(C) if not ck.noarc(B,C,l)]; BJ=[ck.Box(uc-uh+(2*j+1)*uh//K,uh//K,lo,hi) for j in range(K)]; reg={}; rg={}
    for l in F:
        v={}
        for sg in (-1,1):
            h=ck.hend(B,C,l,sg)
            if h:
                k=ck.end(B,C,l,h[0],h[1],sg)
                if k is not None and k<St.T//4: v[sg]=(h[0],h[1],k)
        if len(v)==2 and rend(v[-1],0,1)[1]<=rend(v[1],0,1)[0]: reg[l]=v; rg[l]=[rend(v[-1],(2*j+1)/K-1,K)+rend(v[1],(2*j+1)/K-1,K) for j in range(K)]
        else: rg[l]=[crude(BJ[j],C,l) for j in range(K)]
    co={l:[1,1] for l in rg}; cen={l:sum(sum(r) for r in R if r)/4/max(1,sum(1 for r in R if r)) for l,R in rg.items()}
    for (x,y) in rg:
        for dx,dy in ((2,0),(1,1),(1,-1)):
            m=(x+dx,y+dy)
            if m not in rg or not any(rg[m]) or not any(rg[(x,y)]): continue
            A,Bm=(x,y),m; t=round((cen[A]-cen[Bm])/TU)*TU
            if cen[A]>cen[Bm]+t: A,Bm=Bm,A; t=-t
            if A in reg and Bm in reg:
                f=lambda w:rend(w,0,1); (s0,s1),(e0,e1)=f(reg[A][-1]),f(reg[A][1]); (p0,p1),(q0,q1)=[(u+t,v+t) for u,v in (f(reg[Bm][-1]),f(reg[Bm][1]))]
                if p1<=e0 and s1<=p0 and e1<=q0: co[A][1]-=1; co[Bm][0]-=1; (St.run(-1,0,St.n) if t>0 else St.run(1,0,St.n) if t<0 else None); continue
            L=[]
            for ra,rb in zip(rg[A],rg[Bm]):
                if not ra or not rb: L.append(None); continue
                rb=[v+t for v in rb]; sl,eh=max(ra[0],rb[0]),min(ra[3],rb[3]); L.append((sl,max(ra[1],rb[1]),min(ra[2],rb[2]),eh) if eh>sl else None)
            unit(St,2,1,L)
    for l in rg:
        if l in reg:
            if co[l][0]: ck.uend(St,co[l][0],*reg[l][-1])
            if co[l][1]: ck.uend(St,-co[l][1],*reg[l][1])
        else: unit(St,1,-1,rg[l])
    return St
