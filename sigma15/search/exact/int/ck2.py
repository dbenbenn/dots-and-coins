"""ck2.py : units for tangent arcs (closed form), gaps and small lenses between regular arcs, swallowed arcs; exact integers as in ck.py. Positions 2^-40 rad.
region(B,C,n) -> Str_ ; env NOTG=1 / NOGAP=1 switch the new units off."""
import sys,os; sys.path[:0]=['exact/int']; import ck,math
from ck import *
KMAX=ck.TU//int(os.environ.get("KM","512")); isq=math.isqrt; NOTG,NOGAP=os.environ.get('NOTG'),os.environ.get('NOGAP')
def polrng(p,sc):
    """range of a polynomial, squares in [0,1], shifted down by sc bits (outward)"""
    d=2*p[0]+p[4]+p[6]+p[9]; v=abs(p[4])+abs(p[6])+abs(p[9])+2*(abs(p[1])+abs(p[2])+abs(p[3])+abs(p[5])+abs(p[7])+abs(p[8])); return (d-v)>>(sc+1),-((-d-v)>>(sc+1))
def tang(B,C,l):
    """model of a tangent arc: (fc, df, m, p, v, e): center fc +- df (positions), half width sqrt(t), |t - (m + p u + v z)| <= e (positions^2), u uniform; None: refused"""
    lx,j=l; U0,V0=[sum(q) for q in zip((-0.,-0.))] if 0 else (0,0)
    f0=math.atan2(B.Yy[0]/ONE-j*math.sqrt(3),B.Yx[0]/ONE-lx); a=rnd(f0/(2*pi)*NA)%NA       # hint: table angle of the center
    c,s=trig(a); A=add(cst(lx*ONE),sm(-1,B.Yx)); Bb=add(cst(j*S3),sm(-1,B.Yy)); U=add(sm(c,A),sm(s,Bb)); V=add(sm(c,Bb),sm(-s,A)); N=lx*lx+3*j*j; ek=B.eY+C.k0+4
    T1=add(add(C.r2,cst(N<<2*S)),sm(-2,add(sm(lx*ONE,B.Yx),sm(j*S3,B.Yy)))); g=add(sm(1<<S,T1),sm(2,mul(C.r,U)))      # scale 3S
    u0,u1=polrng(U,S); v0,v1=polrng(V,S); u0-=ek; u1+=ek; v0-=ek; v1+=ek
    if u1>=0: return None
    lo,hi=-u1,-u0; vm=max(abs(v0),abs(v1)); w=(vm<<S)//lo+1                                         # |tan om| <= w
    if w>ONE//8: return None
    Rlo,Rhi=lo,hi+(hi*w*w>>(2*S))+1; r0,r1=C.rc-C.rho,C.rc+C.rho; l0,l1=(1<<96)//(r1*Rhi),-((-(1<<96))//(r0*Rlo))      # 1/(r R) at scale 40
    lc=(l0+l1)//2; dl=l1-lc+1; eg=errG(B,C,l,0,absG3(g),True); gm=absG3(g)+eg
    sh=3*S+40-80; q=[-(x*lc>>sh) for x in g]; Hm=(gm*l1>>S)+1                             # H at scale 80 ; Hm bound of H at scale 40
    if Hm>1<<37 or gm>ONE: return None                                                  # as Tan.ok
    e=(eg*lc<<12)+(gm*dl<<12)+((w*w)<<(80-2*S))+ (Hm*Hm*2//11)+(Hm*w*w>>(2*S-40))+16
    x,y,z=q[1],q[2],q[3]; m=q[0]+(((w*w)<<(80-2*S))>>1)+(Hm*Hm//22)+q[4]//3+q[6]//3+q[9]//2
    if abs(x)<abs(y): x,y=y,x; q[4],q[6]=q[6],q[4]
    p=abs(x); v=abs(z); e+=abs(y)+sum(map(abs,(q[4],q[6])))*2//3+abs(q[9])//2+abs(q[5])+abs(q[7])+abs(q[8])+4; P=max(p,v//2,1<<44); e+=P-p
    fa=lambda t:rnd(t*2**40/ONE)                                                            # angle of the center: alpha_0 - asin(V / R)
    d0,d1=-(-v0<<S)//-lo if 0 else (v0<<S)/lo,(v1<<S)/lo; d0,d1=min(d0,(v0<<S)/hi),max(d1,(v1<<S)/hi)
    fc=a*STEP-fa((d0+d1)/2); df=fa((d1-d0)/2)+fa(w*w*w/ONE**2/6*1.1)+2
    return fc,df,m,P,z,e
def absG3(g): a,b=polrng(g,2*S); return max(abs(a),abs(b))
def Fd(T,d): return (T-d)**2*(2*T+d) if T>d else 0
def utang(St,sg,M):
    """interval [f - h, f + h], |f - fc| <= df, h^2 = (m + P u + z v)+ up to e"""
    fc,df,m,P,z,e=M; T=St.T; sq=lambda x:isq(x) if x>0 else 0; v=abs(z)
    if m+P+v+e<=0: return 0
    hm=sq(m+P+v+e)+1; hl=sq(m-P-v-e); u=(m-z,m+z); R=[(sq(x+P),sq(x-P)) for x in u]; Pp,Mm=sq(m+v+P),sq(m-v-P); Pm,Mp=sq(m-v+P),sq(m+v-P); Pe=sq(m+v+e+P)+1; me=sq(m-v-e-P)
    W=lambda i,d:(Fd(R[i][0],d)-Fd(R[i][1],d))//(6*P)
    w=lambda t,d:max(t-d,0)
    ch=lambda d:cdiv(v*(w(Pp+1,d)-w(Pm,d)+w(Mp+1,d)-w(Mm,d)),4*P)+cdiv(e*(w(Pe,d)-w(me,d)),2*P)+4+cdiv(4*(Pe*(Pe-d) if Pe>d else 0),2*P)       # chord in z, error e of t, roots rounded
    i0=(fc-df-hm)//T; i1=(fc+df+hm)//T; t0=[];t1=[];k=[]; c0=2*ch(0)
    for i in range(i0,i1+1):
        if i==i0: t0.append(2*W(0,0)); t1.append(2*W(1,0)); k.append(min(c0,2*(hm-hl)) if 0 else c0); continue
        d=i*T-fc
        if d>=0: a0,a1,c=W(0,d),W(1,d),ch(d)
        else: a0,a1,c=2*W(0,0)-W(0,-d),2*W(1,0)-W(1,-d),c0
        t0.append(a0); t1.append(a1); k.append(df+max(c,ch(abs(d))+ (0 if d>=0 else c0)))
    St.dep(1,sg,i0,t0,t1,k,k[0]); return k[0]
def ends_(w): a,P,k=w; m=a*STEP+4096*P[0]; r=4096*(abs(P[1])+abs(P[2])+abs(P[3]))+k; return m-r,m+r
def ugap(St,sg,A,B,ta,tb):
    """interval [a, max(a, b)] between two linear ends A, B (hints), whole turns ta, tb added"""
    d=[4096*(q-p) for p,q in zip(A[1],B[1])]; b=(B[0]-A[0])*STEP+d[0]+tb-ta; ka=A[2]+B[2]; p,q,V=abs(d[1]),abs(d[2]),abs(d[3]); v=d[3]; pt=max(p,q,1); mi=min(p,q); T=St.T
    cq=min(cdiv(mi,2),cdiv(mi*mi,12*pt)); chi=min(cdiv(V,2),cdiv(V*V,4*pt))+cq; h=chi//2; k=ka+chi-h+2
    if b+p+q+V+ka<=0: return
    f=lambda u:law(u,pt)+cq-h
    a0,a1=ends_(A); a0+=ta; a1+=ta; b1=ends_(B)[1]+tb; lo,hi=a0,max(a1,b1); i0,i1=lo//T,hi//T; x0,x1=f(b-v),f(b+v); t0=[x0];t1=[x1];kk=[k]
    for i in range(i0+1,i1+1):           # inside: between nothing and everything
        t0.append(x0//2); t1.append(x1//2); kk.append(max(x0,x1)//2+k+1)
    St.dep(2,sg,i0,t0,t1,kk,k)
def cru(B,C,l):
    """crude ranges: table angles (outer, inner, inner, outer) or None; the third entry of the result tells whether an inner angle is known"""
    f0=math.atan2(-l[1]*math.sqrt(3),-l[0]) if l!=(0,0) else 0; a0=round(f0/(2*math.pi)*NA)
    def srch(d,test):
        i=1
        while i<NA//4 and not test(a0+d*i): i*=2
        if i>=NA//4:
            i=NA*3//8                                                    # small r: nearly half a turn
            if not test(a0+d*i): return None
            lo,hi=NA//6,i
        else: lo,hi=i//2,i
        while hi-lo>1:
            m=(lo+hi)//2
            if test(a0+d*m): hi=m
            else: lo=m
        return a0+d*hi
    o=[srch(d,lambda a:outside(B,C,l,a) and side(B,C,l,a)==d) for d in (-1,1)]
    if None in o: return None
    inn=[a for a in range(o[0],o[1]+1,max(1,(o[1]-o[0])//24)) if inside(B,C,l,a)]; return (o[0],inn[0],inn[-1],o[1],True) if inn else (o[0],o[1],o[0],o[1],False)
def kinds(B,C,l,n):
    """the cheapest description of the arc of the disk l: (1, {-1: (a, P, k), 1: ...}), (0, M), (2, ranges in table angles), or None"""
    v={}; O=[]; T=ck.TU//n
    for sg in (-1,1):
        h=hend(B,C,l,sg)
        if h:
            k=end(B,C,l,h[0],h[1],sg)
            if k is not None and k<ck.TU//8: v[sg]=(h[0],h[1],k)
    if len(v)==2 and ends_(v[-1])[1]<=ends_(v[1])[0]:
        if max(v[-1][2],v[1][2])<T//8: return 1,v
        O.append((1,v))
    M=None if NOTG else tang(B,C,l)
    if M: O.append((0,M))
    if len(v)<2 or not M or max(v[-1][2],v[1][2])>=T//2 if v else True:
        c=cru(B,C,l)
        if c: O.append((2,c))
    def cost(o):
        St=Str_(n)
        if o[0]==1: uend(St,1,*o[1][-1]); uend(St,-1,*o[1][1])
        elif o[0]==0: utang(St,-1,o[1])
        else: ucrude(St,1,-1,*[a*STEP+ck.TU for a in o[1][:4]])
        return sum(St.los)
    return min(O,key=cost) if len(O)>1 else O[0] if O else None
def triv(n):
    """nothing is known (hints without lattice points)"""
    s=Str_(n); s.m0=[s.T//2]*n; s.m1=[s.T//2]*n; s.rs=[s.T//2+1]*n; s.far=1; s.info=[0]*7; return s
def region(B,C,n,nu=None):
    St=Str_(n); X=[l for l in annulus(C) if not noarc(B,C,l)]; reg={}; rg={}; tg={}
    import ckpiece
    for l in X:
        o=kinds(B,C,l,n)
        if o is None: return triv(n)
        if o[0]==1: v=o[1]; reg[l]=v; rg[l]=ends_(v[-1])+ends_(v[1])
        elif o[0]==0:
            fc,df,m,P,z,e=M=o[1]; t=m+P+abs(z)+e
            if t<=0: continue
            # same lift as the regular arcs
            f0=math.atan2(-l[1]*math.sqrt(3),-l[0]) if l!=(0,0) else 0; w=round((fc-f0*2**40)/TU)*TU; M=(fc-w,)+M[1:]; fc-=w
            hm=isq(t)+1; hl=isq(max(0,m-P-abs(z)-e)); tg[l]=M; rg[l]=(fc-df-hm,fc+df-hl,fc-df+hl,fc+df+hm)
        else: rg[l]=tuple(STEP*a for a in o[1][:4])
    fl={l:[0,0] for l in rg}; St.info=[len(reg),len(tg),len(rg)-len(reg)-len(tg),0,0,0,0]
    for a in rg:
        for dx,dy in ((2,0),(1,1),(1,-1)):
            b=(a[0]+dx,a[1]+dy)
            if b not in rg: continue
            A,Bm=a,b; ta=tb=0; ca,cb=[(rg[x][0]+rg[x][3])//2 for x in (a,b)]
            if cb+TU//2<ca: tb=TU
            elif ca+TU//2<cb: ta=TU
            if ca+ta>cb+tb: A,Bm=b,a; ta,tb=tb,ta
            ra=[v+ta for v in rg[A]]; rb=[v+tb for v in rg[Bm]]
            if rb[3]>=ra[0]+TU or ra[3]>=rb[0]+TU: return triv(n)                       # may meet at both ends
            if ra[3]<=rb[0]: continue
            if ra[1]<=rb[0] and ra[3]<=rb[2] and not fl[A][1] and not fl[Bm][0]:
                if rb[1]<=ra[2] and A in reg and Bm in reg: fl[A][1]=fl[Bm][0]=1; St.info[3]+=1; (St.run(-1,0,n) if tb else St.run(1,0,n) if ta else None); continue
                if A in reg and Bm in reg and not NOGAP:
                    e,s=reg[A][1],reg[Bm][-1]; St.info[4]+=1; dm=(s[0]-e[0])*STEP+4096*(s[1][0]-e[1][0])+tb-ta
                    if dm<0: fl[A][1]=fl[Bm][0]=1; (St.run(-1,0,n) if tb else St.run(1,0,n) if ta else None); ugap(St,1,e,s,ta,tb)      # gap: disks - lens = union
                    else: ugap(St,1,s,e,tb,ta)                                                                                       # small lens
                    continue
            for p,q,x in ((ra,rb,A),(rb,ra,Bm)):                                 # swallowed
                if q[1]<=p[0] and p[3]<=q[2] and fl[x]==[0,0]: fl[x]=[1,1]; St.info[5]+=1; break
            else: St.info[6]+=1; ucrude(St,2,1,max(ra[0],rb[0]),max(ra[1],rb[1]),min(ra[2],rb[2]),min(ra[3],rb[3]))
    for l in rg:
        if l in reg:
            if not fl[l][0]: uend(St,1,*reg[l][-1])
            if not fl[l][1]: uend(St,-1,*reg[l][1])
        elif fl[l]==[1,1]: continue
        elif fl[l]!=[0,0]: raise Exception('one end of a singular arc canceled',l)
        elif l in tg: utang(St,-1,tg[l])
        else: ucrude(St,1,-1,*rg[l])
    return St
