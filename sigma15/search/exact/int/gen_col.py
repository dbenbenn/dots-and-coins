"""gen_col.py : the bins of gen_bin2.py as Lean terms for `colGeo` (NumColS.lean, theorem `colGeo_ok` in NumCol.lean). Run from the folder `fifteen`; needs NumColS and NumTabV built.

  col(a0, a1, l, ld, sr, uh)  -> bin of bin2 with pieces from left to right, areas, weights, boxes, ew, et as the check wants them, or None (empty)
  args(B)                     -> ('a0 a1 la lb ld', list, 'ew et V0 V1') for `colGeo tab .. L ..`
  geo(B)                      the integer check of everything but the boxes of kinds 0, 1 (same arithmetic as in Lean)
  python: gen_col.py file nu ns sr uh OUT.lean : all bins of the grid with `decide +kernel`, one theorem each;  gen_col.py test : small cases and negative tests;  gen_col.py mc nu ns sr uh : numerical check of the blobs"""
import sys,math,os,re,subprocess,random; sys.path[:0]=['exact/int']; import ck,gen,gen_bin as g,gen_edge as ge,gen_bin2 as G
O,STEP=1<<28,ck.STEP; U80=1<<80; cdiv=lambda a,b:-((-a)//b)
def ab(p,q,uh,l,ld):
    """abD, abU"""
    if l<=ld or g.levD(l,ld)+1<=g.secD(p): return g.pos(ge.tnD(q)-(ge.tnU(p)+uh*(STEP+1)*l//ld+1)),g.pos(ge.tnU(q)-(ge.tnD(p)+uh*(STEP-1)*l//ld))
    return g.gapD(p,q,l,ld),g.gapU(p,q,l,ld)
def area(P):
    p,q=P.uc-P.uh,P.uc+P.uh; x,y=ab(p,q,P.uh,P.la,P.ld),ab(p,q,P.uh,P.lb,P.ld); return g.pos(x[0]-y[1]),g.pos(x[1]-y[0])
def csqrt(a): r=math.isqrt(a); return r+(r*r<a)
def cbox(uc,uh,r,eq):
    """constant box: center at the distance r (units), radii r +- eq"""
    c,s=ck.trig(uc); t=uh*(STEP+1); x,y=(r*c+O//2)//O,(r*s+O//2)//O; assert max(abs(x*O-r*c),abs(y*O-r*s))+r<=2*O
    return ge.Piece([x,0,0,0,0,0],[y,0,0,0,0,0],[r,0,0,0,0,0],eY=3+csqrt(cdiv(eq*eq*U80+r*(r+eq)*t*t,U80)),eq=eq)
def blobbox(P):
    lo=math.isqrt((P.la<<56)//P.ld); hi=min(csqrt(cdiv(P.lb<<56,P.ld)),csqrt(g.secU(P.uc+P.uh)<<16)); r=(lo+hi)//2; return cbox(P.uc,P.uh,r,max(hi-r,r-lo)),cbox(P.uc,P.uh,O,0)
def finish(B):
    """ew, et for the weights"""
    L=B.L; B.V0,B.V1=sum(P.v0 for P in L),sum(P.v1 for P in L); B.ew=cdiv(16384*sum(g.pos(P.w*B.V1-65536*P.v0) for P in L),B.V1)
    B.et=max(max(cdiv(P.v1<<46,P.w*B.V0),(2<<30)-(P.v0<<46)//(P.w*B.V1)) for P in L)-(1<<30); B.eta=B.et/2**30
def weights(L):
    g.weights(L)
    for P in L:
        if P.w==0: P.w=1; max(L,key=lambda P:P.w).w-=1
def col(a0,a1,l,ld,sr=1,uh=4,ey=3e-4):
    B=G.bin2(a0,a1,l,ld,sr,uh,ey)
    if B is None: return None
    B.a0,B.a1,B.ld=a0,a1,ld*G.FN; B.la,B.lb=B.ld+l*G.FN,B.ld+(l+1)*G.FN
    for P in B.L:
        if P.kind==2: P.v0,P.v1=area(P)
        P.H="⟨0, 0, 0, 0, 0, 0, 0, []⟩"
    if any(P.v0<1 for P in B.L): raise ValueError('area of a blob not positive',a0,a1,l,ld)
    B.L.sort(key=lambda P:(P.uc,P.la)); weights(B.L); finish(B); return B
def boxes(P):
    """Lean text of box, box of the directions, hints"""
    if hasattr(P,'txt'): return P.txt
    if P.kind==2: z=blobbox(P); P.txt=(z[0].lean(),z[1].lean(),P.H)
    elif P.kind==0: P.txt=(gen.regionL(P.uc,P.uh,P.la,P.lb,P.ld)[0],ge.unitL(P.uc,P.uh).lean(),P.H)
    else: r=ge.RATIO; ge.RATIO=8; e=ge.edgeL(P.uc,P.uh,P.la,P.ld); ge.RATIO=r; P.txt=(e.b.lean(),e.bM.lean(),e.args()[3])
    return P.txt
def pc(P): b,bM,H=boxes(P); return f'⟨{P.kind}, {P.uc}, {P.uh}, {P.la}, {P.lb}, {b}, {bM}, {P.v0}, {P.v1}, {H}, {P.w}⟩'
def args(B): return f'{B.a0} {B.a1} {B.la} {B.lb} {B.ld}','['+', '.join(map(pc,B.L))+']',f'{B.ew} {B.et} {B.V0} {B.V1}'
def fills(B):
    p=q=B.L[0].uc-B.L[0].uh; l=B.la
    if not (B.a0<=p and (p==B.a0 or g.below(p,B.la,B.ld))): return False
    for P in B.L:
        if P.uc!=p+P.uh or not (P.la==B.la if p==q else P.la==l and P.uc+P.uh==q): return False
        q=P.uc+P.uh
        if P.kind==1:
            if not (3*B.lb==4*B.ld or g.below(q,B.lb,B.ld)): return False
            p=q
        else:
            if not P.la<=P.lb<=B.lb: return False
            if P.lb==B.lb: p=q
            else: l=P.lb
    return p==q==B.a1
def geo(B):
    ok=fills(B) and sum(P.w for P in B.L)==65536 and 1<=B.V0<=sum(P.v0 for P in B.L) and sum(P.v1 for P in B.L)<=B.V1
    for P in B.L:
        ok&=P.v1<<46<=((1<<30)+B.et)*P.w*B.V0 and g.pos((1<<30)-B.et)*P.w*B.V1<=P.v0<<46
        if P.kind==2: v=area(P); ok&=1<=P.v0<=v[0] and v[1]<=P.v1
    return ok and 16384*sum(g.pos(P.w*B.V1-65536*P.v0) for P in B.L)<=B.ew*B.V1
W=os.path.expanduser('~/claude/prove2me_workspace')
HEAD=['import Solutions.Sigma15.NumColS','import Solutions.Sigma15.NumTabV','set_option maxRecDepth 1000000','set_option exponentiation.threshold 100000','set_option autoImplicit false','namespace SigmaFifteen.Num.TC']
def lean(p,*o): return subprocess.run(['lake','env','lean',*o,p],cwd=W,capture_output=True,text=True,env=dict(os.environ,LEAN_PRIORITY='8')).stdout
def grid(nu,ns,sr,uh):
    w=256//nu
    for l in range(12*ns):
        for j in range(nu):
            B=col(w*j,w*j+w,l,36*ns,sr,uh)
            if B: yield l,j,B
def true_area(P):
    """fine sum of the width over the directions, unit 1 / (sqrt 3 2^40)"""
    N=20000; a,b=[2*math.pi*(P.uc+s*P.uh)/ck.NA for s in (-1,1)]; h=(b-a)/N; lo,hi=P.la/P.ld,4/3 if P.kind==1 else P.lb/P.ld; return sum(max(lo,min(hi,1/math.cos(a+h*(i+.5))**2))-lo for i in range(N))*h*2**39
if __name__=='__main__':
    if sys.argv[1]=='file':
        nu,ns,sr,uh=map(int,sys.argv[2:6]); L=HEAD[:]; n=[0]*3
        for l,j,B in grid(nu,ns,sr,uh):
            assert geo(B); a,t,e=args(B); L+=[f'def L{l}_{j} : List Pc := {t}',f'theorem t{l}_{j} : colGeo tabV {a} L{l}_{j} {e} = true := by decide +kernel']
            for P in B.L: n[P.kind]+=1
        open(sys.argv[6],'w').write('\n'.join(L+['end SigmaFifteen.Num.TC',''])); print('bins',sum(x.startswith('theorem') for x in L),'pieces: full, edge, blob',n)
    elif sys.argv[1]=='mc':
        random.seed(1); m=w=0; k=0; q=[]
        for l,j,B in grid(*map(int,sys.argv[2:6])):
            assert geo(B); A=2**39*sum(true_area(P)/2**39 for P in B.L); assert B.V0-10<=A<=B.V1+10
            for P in B.L:
                if P.kind!=2: continue
                k+=1; t=true_area(P); assert P.v0<=t<=P.v1,(l,j,P.uc,P.v0,t,P.v1); q.append((P.v1-P.v0)/t); b,bM=blobbox(P)
                for i in range(4000):
                    u=2*math.pi*(P.uc+P.uh*(random.choice((-1,1)) if i%4==0 else random.uniform(-1,1)))/ck.NA; lo,hi=P.la/P.ld,min(P.lb/P.ld,1/math.cos(u)**2)
                    if hi<lo: continue
                    r=math.sqrt(random.choice((lo,hi)) if i%3==0 else random.uniform(lo,hi)); d=math.hypot(r*math.cos(u)*O-b.Yx[0],r*math.sin(u)*O-b.Yy[0]); assert d<=b.eY and abs(r*O-b.q[0])<=b.eq,(l,j,P.uc); m=max(m,d/b.eY)
                    d=math.hypot(math.cos(u)*O-bM.Yx[0],math.sin(u)*O-bM.Yy[0]); assert d<=bM.eY; w=max(w,d/bM.eY)
        print('blobs',k,'largest distance / eY: point %.3f, direction %.3f'%(m,w),'; relative width of the area brackets: median %.1e, largest %.1e'%(sorted(q)[k//2],max(q)))
    else:
        L=HEAD[:]; exp=[]
        def add(m,B,v=False): a,t,e=args(B); L.append(f'theorem x{len(exp)} : colGeo tabV {a} {t} {e} = {str(v).lower()} := by decide +kernel'); exp.append(m)
        def neg(m,B,P,**c):
            """changed fields of one piece"""
            o={k:getattr(P,k) for k in c}; old=boxes(P); P.__dict__.update(c); add(m,B); P.__dict__.update(o); P.txt=old
        for a in ((0,32,0,36,1,4),(192,224,7,36,1,4),(224,256,11,36,1,4),(96,128,4,72,2,2),(192,224,0,36,1,4)):
            B=col(*a); assert geo(B); add(f'{a} true',B,True); K={P.kind:P for P in B.L}; print(a,[(P.kind,2*P.uh,P.w) for P in B.L],'ew %.5f et %.4f'%(B.ew/2**30,B.eta)); X=B.L[:]
            for k,P in K.items():
                neg(f'{a} area up, kind {k}',B,P,v0=P.v1+1); neg(f'{a} area down, kind {k}',B,P,v1=P.v0-1); neg(f'{a} weight',B,P,w=P.w+1); neg(f'{a} direction',B,P,uc=P.uc+1); neg(f'{a} level',B,P,la=P.la-1)
                if k!=1: neg(f'{a} upper level',B,P,lb=P.lb-1)
            for n in ('ew','et','V1'):
                v=getattr(B,n); setattr(B,n,v-1); 
                if v: add(f'{a} {n}',B)
                setattr(B,n,v)
            B.V0+=1; add(f'{a} V0',B); B.V0-=1
            c=X[len(X)//2].uc
            for m,Y in (('column missing',[P for P in X if P.uc!=c]),('first piece missing',X[1:]),('last piece missing',X[:-1]),('two pieces exchanged',X[1::-1]+X[2:])):                    # weights, areas, ew, et right for the rest
                if len(Y) and Y!=X and (len(Y)<len(X) or len(X)>1): B.L=Y; v=(B.V0,B.V1,B.ew,B.et,[P.w for P in X]); weights(Y); finish(B); add(f'{a} {m}',B); B.V0,B.V1,B.ew,B.et=v[:4]; [setattr(P,'w',x) for P,x in zip(X,v[4])]
            B.L=X
            if 2 in K:
                P=K[2]; b,bM=blobbox(P)
                for m,z,i,c in (('eY','b',0,dict(eY=b.eY-8)),('radius','b',0,dict(eq=b.eq-3)),('eY of the directions','M',1,dict(eY=bM.eY-2))):
                    q=(b,bM)[i]; o={k:getattr(q,k) for k in c}; q.__dict__.update(c); neg(f'{a} blob box {m}',B,P,txt=(b.lean(),bM.lean(),P.H)); q.__dict__.update(o)
                q=ge.Piece([-v for v in b.Yx[:3]]+[0]*3,[-v for v in b.Yy[:3]]+[0]*3,[b.q[0]]+[0]*5,b.eY,b.eq); neg(f'{a} blob box opposite point',B,P,txt=(q.lean(),bM.lean(),P.H))
        open('/tmp/TCol.lean','w').write('\n'.join(L+['end SigmaFifteen.Num.TC',''])); o=lean('/tmp/TCol.lean'); bad=[int(x) for x in re.findall(r'TCol\.lean:(\d+):\d+: error',o)]
        print(len(exp),'statements; not as expected:',[exp[i-len(HEAD)-1] for i in bad])
