"""ck.py : exact integer prototype of the Lean checker (integers only below the line HINTS; floating point only to guess).
Units: positions 2^-40 radian, turn = TU = NA * STEP; table angles a / NA turns, NA = 3072; lengths, cosines, radians at scale 2^28."""
import math
S=28; ONE=1<<S; NA=3072; STEP=2248839617; TU=NA*STEP; pi=math.pi
MON=['b','x','y','z','xx','xy','yy','xz','yz','zz']; IDX={0:(0,0,0),1:(1,0,0),2:(0,1,0),3:(0,0,1),4:(2,0,0),5:(1,1,0),6:(0,2,0),7:(1,0,1),8:(0,1,1),9:(0,0,2)}; INV={v:k for k,v in IDX.items()}
PT=[[INV.get(tuple(p+q for p,q in zip(IDX[i],IDX[j]))) for j in range(10)] for i in range(10)]
def mul(a,b):
    r=[0]*10
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if y and PT[i][j] is not None: r[PT[i][j]]+=x*y
    return r
def add(a,b): return [x+y for x,y in zip(a,b)]
def sm(c,a): return [c*x for x in a]
def cst(c): return [c]+[0]*9
def rnd(x): return math.floor(x+.5)
from functools import lru_cache
@lru_cache(None)
def trig(a): t=2*pi*(a%NA)/NA; return rnd(math.cos(t)*ONE),rnd(math.sin(t)*ONE)       # error <= 1 unit each (proved from the table)
S3=rnd(math.sqrt(3)*ONE)
TILE=lambda n: TU//n
class Box:
    """directions uc +- uh (table angles / 2), levels lo + (hi-lo)(1+y)/2, full band; y = q (cos u, sin u) as polynomials Yx, Yy; error eY (units), a1, a2: sums of the linear, quadratic coefficients of Yx and Yy together"""
    def __init__(B,uc,uh,lo,hi):
        B.uc,B.uh=uc,uh; c,s=trig(uc); th=rnd(2*pi*uh/NA*ONE); m=(lo+hi)/2; w=(hi-lo)/2; q0=math.sqrt(m)
        B.q=[rnd(q0*ONE),0,rnd(w/(2*q0)*ONE),0,0,0,rnd(-w*w/(8*q0**3)*ONE),0,0,0]
        Cu=[c,-(s*th>>S),0,0,-(c*th*th>>(2*S+1)),0,0,0,0,0]; Su=[s,(c*th>>S),0,0,-(s*th*th>>(2*S+1)),0,0,0,0,0]
        sh=lambda p:[v>>S for v in p]; B.Yx,B.Yy=sh(mul(B.q,Cu)),sh(mul(B.q,Su)); B.lin=0
        B.a1=sum(abs(B.Yx[i])+abs(B.Yy[i]) for i in (1,2,3)); B.a2=sum(abs(B.Yx[i])+abs(B.Yy[i]) for i in range(4,10))
        t=th/ONE; q1,q2=B.q[2]/ONE,abs(B.q[6])/ONE; B.eq=math.ceil(w**3/(16*q0**5)*1.3*ONE)+4; B.eY=math.ceil((1.16*t**3/6*(1+.4*t)+ (w**3/(16*q0**5))*1.3+ (q1*t*t/2+q2*t+q2*t*t))*ONE)+18                # |Y - (Yx,Yy)| in the plane; eY, eq pass boxChk (NumTab.lean)
class Cell:
    """distances r0 to r1; integers: exactly, in units of 2^-28"""
    def __init__(C,r0,r1): ex=isinstance(r0,int); C.r0,C.r1=(r0,r1) if ex else (rnd(r0*ONE),rnd(r1*ONE)); assert not ex or (r1-r0)%2==0; C.rc=(C.r0+C.r1)//2; C.rho=(C.r1-C.r0)//2 if ex else (C.r1-C.r0+1)//2+1; C.r=[C.rc,0,0,C.rho]+[0]*6; C.r2=mul(C.r,C.r); C.rp=C.rc+C.rho; C.Rp=C.rp+(7*ONE//2); R=C.Rp//ONE+1; C.k0=2*R*(2*R)*2+2*R*(R+2)*2+16      # cos, sin: 2 r |c| 2 units; sqrt 3: 2 |j| |X - y| units
def G(B,C,l,a,th):
    """polynomial of |r e(alpha) - (y - l)|^2 - |y|^2 at scale 5S, alpha = table angle a + th (radians, scale S)"""
    lx,j=l; c,s=trig(a); A=add(cst(lx*ONE),sm(-1,B.Yx)); Bb=add(cst(j*S3),sm(-1,B.Yy)); U=add(sm(c,A),sm(s,Bb)); V=add(sm(c,Bb),sm(-s,A)); N=lx*lx+3*j*j
    T1=add(add(sm(1<<3*S,C.r2),cst(N<<5*S)),sm(-1,add(sm(lx<<(4*S+1),B.Yx),sm((j*S3)<<(3*S+1),B.Yy))))
    W=sm(1<<(2*S+1),U)
    if th: tt=mul(th,th); W=add(W,add(sm(1<<(S+1),mul(th,V)),sm(-1,mul(tt,U))))
    return add(T1,mul(C.r,W)),V
def errG(B,C,l,t,g=0,old=False):
    """dropped terms, cubic terms, errors of the tables (scale S, rounded up): e0 + e1 t + e2 t^2 + e3 t^3; g: upper bound of |G| (scale S).
    An error dy of y changes G by 2 dy.(X + l), and w = |X + l| satisfies w^2 - 2 q w <= G, so w <= 2 q + sqrt G <= 5/2 + (1 + G); also w <= r + |l| (errN in Num.lean; old: errG)"""
    up=lambda x:(x>>S)+1; a=B.a1+B.a2
    e0=up(2*C.rho*B.a2)+C.k0
    e1=up(2*C.rp*B.a2)+up(2*C.rho*a); e2=up(C.rp*a)+up(C.rho*(a+C.Rp)); e3=up(C.rp*C.Rp)
    E=e0+up(t*(e1+up(t*(e2+up(t*e3))))); k=(4*ONE if l!=(0,0) else 0)+2*C.rp+C.rho; return E+up(B.eY*(k if not old and l[0]**2+3*l[1]**2<=4 and k<=7*ONE else 7*ONE+2*(g+E)))
SC=5*S
def absG(g): d=g[4]+g[6]+g[9]; return -((-(abs(2*g[0]+d)+abs(g[4])+abs(g[6])+abs(g[9])+2*(abs(g[1])+abs(g[2])+abs(g[3])+abs(g[5])+abs(g[7])+abs(g[8]))))>>(4*S+1))     # squares lie in [0, 1]
def rng(g): d=2*g[0]+g[4]+g[6]+g[9]; v=abs(g[4])+abs(g[6])+abs(g[9])+2*(abs(g[1])+abs(g[2])+abs(g[3])+abs(g[5])+abs(g[7])+abs(g[8])); return d-v>>4*S+1,-((-d-v)>>4*S+1)
def end(B,C,l,a,P,sgn):
    """regular end (sgn +1 end, -1 start): alpha = a + P, P linear with coefficients at scale S (radian; 4096 units of position each); returns the deviation in units of position or None"""
    th=list(P)+[0]*6; t=sum(map(abs,P)); g,V=G(B,C,l,a,th); ag=absG(g); tot=ag+errG(B,C,l,t,ag)
    v=(sgn*V[0]>>S)-(B.a1+B.a2+B.eY)-(C.Rp*t>>S)-C.k0                    # V = cross(e, l - y), positive at the end of an arc, negative at the start
    if v<=0: return None
    d0=(tot<<S)//((2*(C.rc-C.rho)*v>>S)+1)+1; dm=2*d0; v-=(C.Rp*dm>>S)+1      # dm: largest deviation allowed
    if (2*(C.rc-C.rho)*v)>>S<1: return None
    de=(tot<<S)//((2*(C.rc-C.rho)*v)>>S)+1
    if de>dm: return None
    return de*4096+(t>>19)+2
def outside(B,C,l,a):  # all points of the box: angle a not in the arc
    g,V=G(B,C,l,a,None); lo=rng(g)[0]; return lo>0 and lo>errG(B,C,l,0,lo) or outhex(B,C,l,a)
def outhex(B,C,l,a):
    """|l|^2 >= 2 l.y in the hexagon, so G >= r (r + 2 e.(l - y))"""
    c,s=trig(a); U=add(sm(c,add(cst(l[0]*ONE),sm(-1,B.Yx))),sm(s,add(cst(l[1]*S3),sm(-1,B.Yy)))); d=2*U[0]+U[4]+U[6]+U[9]; v=abs(U[4])+abs(U[6])+abs(U[9])+2*(abs(U[1])+abs(U[2])+abs(U[3])+abs(U[5])+abs(U[7])+abs(U[8]))
    return C.rc-C.rho+2*(((d-v)>>S+1)-(B.eY+C.k0+4))>0
def inside(B,C,l,a): g,V=G(B,C,l,a,None); return rng(g)[1]<-errG(B,C,l,0,0)
def side(B,C,l,a):   # +1: a after the direction of the center, -1 before, 0 unknown (cross product), box-wide
    g,V=G(B,C,l,a,None); v=V[0]>>S; e=B.a1+B.a2+B.eY+C.k0; return 1 if v>e else -1 if -v>e else 0
def noarc(B,C,l):
    """|l|^2 - 2 y.l - r^2 >= 2 r q or <= -2 r q on the box"""
    lx,j=l; N=lx*lx+3*j*j; T=add(cst(N<<2*S),sm(-1,add(add(sm(2*lx*ONE,B.Yx),sm(2*j*S3,B.Yy)),C.r2))); rq=sm(2,mul(C.r,B.q)); L=abs(lx)+2*abs(j); e=2*C.Rp*(B.eY+4)+2*C.rp*(B.eq+1)+2*C.rho*getattr(B,'q2',abs(B.q[6]))+1
    lo,hi=add(T,sm(-1,rq)),add(T,rq); return lo[0]-sum(map(abs,lo[1:]))>e or hi[0]+sum(map(abs,hi[1:]))<-e
# ---- units: tails in TU, strings as lists; deposit of (first value, tails) ------------------------------------------------------
class Str_:
    def __init__(s,n): s.n=n; s.T=TILE(n); s.m0=[s.T]*n; s.m1=[s.T]*n; s.dl=[0]*n; s.rs=[0]*n; s.cnt=[0,0,0]; s.los=[0,0,0]
    def dep(s,kd,sg,i0,t0,t1,k,k1):
        n,G_=s.n,len(t0); s.cnt[kd]+=1; s.los[kd]+=sum(k[1:])+k1
        for g in range(G_):
            s.m0[(i0+g)%n]+=sg*(t0[g]-(t0[g+1] if g+1<G_ else 0)); s.m1[(i0+g)%n]+=sg*(t1[g]-(t1[g+1] if g+1<G_ else 0))
            if g: s.dl[(i0+g-1)%n]+=k[g]
        s.rs[(i0+G_-1)%n]+=k1
    def run(s,sg,i,j):
        if j<i: s.run(-sg,j,i); return
        for k in range(i,j): s.m0[k%s.n]+=sg*s.T; s.m1[k%s.n]+=sg*s.T
def law(u,p): return u if u>=p else 0 if u<=-p else (u+p)**2//(4*p)
def cdiv(a,b): return -((-a)//b)
def uend(St,sg,a,P,ka):
    """end alpha = a STEP + b + x X + y Y + z Z, deviation ka; sg * (tiles before the end)"""
    b,px,py,v=[4096*w for w in P]; p,q,V=abs(px),abs(py),abs(v); pt=max(p,q,1); mi=min(p,q); T=St.T; bh=a*STEP+b
    cq=min(cdiv(mi,2),cdiv(mi*mi,12*pt)); chi=min(cdiv(V,2),cdiv(V*V,4*pt))+cq; r=p+q+V+ka; i0=(bh-r)//T; i1=(bh+r)//T; t0=[bh-v-i0*T]; t1=[bh+v-i0*T]; k=[0]; h=chi//2; kk=ka+chi-h+2
    for i in range(i0+1,i1+1): t0.append(law(bh-v-i*T,pt)+cq-h); t1.append(law(bh+v-i*T,pt)+cq-h); k.append(kk)
    St.dep(0,sg,i0,t0,t1,k,ka); St.run(sg,0,i0)
def ucrude(St,kd,sg,sl,sh,el,eh):
    """interval [s, e], s in [sl, sh], e in [el, eh], s <= e (positions in TU)"""
    T=St.T; pp=lambda x:max(x,0); i0=sl//T; i1=eh//T; t=[];k=[]
    for i in range(i0,i1+1):
        g=sl if i==i0 else i*T; U=pp(eh-g)-pp(sl-g); L=pp(pp(el-g)-pp(sh-g)); t.append((U+L)//2); k.append(U-(U+L)//2)
        if i>i0:          # the part before g: tails_dec asks for the error of both parts
            Uh=pp(g-sl)-pp(g-eh); Lh=pp(pp(g-sh)-pp(g-el)); h=t[0]-t[-1]; k[-1]=max(k[-1],Uh-h,h-Lh)
    St.dep(kd,sg,i0,t,t,k,k[0])
# ---- HINTS (floating point) --------------------------------------------------------------------------------------------------------
def fend(B,C,l,sgn,x,y,z):
    q,X,Y=[(p[0]+p[1]*x+p[2]*y+p[4]*x*x+p[5]*x*y+p[6]*y*y)/ONE for p in (B.q,B.Yx,B.Yy)]; X-=l[0]; Y-=l[1]*math.sqrt(3); r=(C.rc+C.rho*z)/ONE; R=math.hypot(X,Y); g=(r*r+R*R-q*q)/(2*r*R); f=math.atan2(Y,X); f0=math.atan2(-l[1]*math.sqrt(3),-l[0]) if l!=(0,0) else 0; f-=2*pi*round((f-f0)/(2*pi))
    return None if abs(g)>1 else (f+sgn*math.acos(g))*2**40
def hend(B,C,l,sgn):
    p=[(x,y,z) for x in (-1,0,1) for y in (-1,0,1) for z in (-1,0,1)]; v=[fend(B,C,l,sgn,*q) for q in p]
    if None in v: return None
    # Taylor quadratic part has mean (xx+yy+zz)/3: b = center + mean of the quadratic terms at -1,0,1 is 2/3; good enough
    P=[sum(w*q[i] for w,q in zip(v,p))/18 for i in range(3)]; D=[w-sum(P[i]*q[i] for i in range(3)) for w,q in zip(v,p)]; b=(max(D)+min(D))/2; a=rnd(b/STEP); return a,[rnd((b-a*STEP)/4096)]+[rnd(x/4096) for x in P]
def annulus(C):
    lo,hi=C.r0/ONE-2.3095,C.r1/ONE+2.3095; m=int(hi)+3
    return [(2*i+(j%2),j) for j in range(-m,m+1) for i in range(-m,m+1) if lo<=math.sqrt((2*i+j%2)**2+3*j*j)<=hi]
