"""gen.py : literals for Lean (Num.lean) from the prototype ck.py"""
import sys; sys.path[:0]=['exact/int']; import ck, math
LW=160; M=1<<3360; POS=dict(b=0,x=7,y=8,z=10,xx=14,xy=15,yy=16,xz=17,yz=18,zz=20)
def pk(p): return sum(c<<(LW*POS[m]) for c,m in zip(p,ck.MON))%M
def table(): return sum(((ck.trig(a)[0]+ck.ONE)|((ck.trig(a)[1]+ck.ONE)<<30))<<(60*a) for a in range(ck.NA))
def cellL(C): return f'(mkCell {C.rc} {C.rho})'
def boxL(B): return f'⟨{pk(B.Yx):#x}, {pk(B.Yy):#x}, {pk([-v for v in B.Yx]):#x}, {pk([-v for v in B.Yy]):#x}, {B.a1}, {B.a2}, {B.eY}, {pk(B.q):#x}, {abs(B.q[6])}, {B.eq}⟩'
def regionL(uc,uh,la,lb,ld):
    """box and arguments of regChk / boxChk (NumTab.lean): directions uc - uh to uc + uh (table angles), levels la / ld to lb / ld; full: lb cos^2 <= ld, 3 lb < 4 ld"""
    assert 1<=uh<=uc and uc+uh<=256 and ld<=la<lb and 3*lb<4*ld and lb*(ck.trig(uc-uh)[0]+1)**2<=ld<<56, 'not a full region'
    return boxL(ck.Box(uc,uh,la/ld,lb/ld)),f'{uc} {uh} {la} {lb} {ld}'
def hrec(a,P,red=1): assert all(abs(v)<1<<27 for v in P); return (a%ck.NA if red else a)|sum((v+(1<<27))<<(13+28*i) for i,v in enumerate(P))
def disk(l): lx,j=l; return lx*ck.ONE%M, j*ck.S3%M, lx*lx+3*j*j

# ---- hints of a region (NumS.lean) ------------------------------------------------------------------------------------------------
def idx(l): lx,j=l; return 128*(j+64)+(lx-j)//2+64
DIR=((2,0),(1,1),(1,-1)); NAH=ck.NA
def ann(C): return sum(1<<idx(l) for l in ck.annulus(C))
def ranges(st):
    """position range of an end (a, P, k)"""
    a,P,k=st; m=a*ck.STEP+4096*P[0]; r=4096*(abs(P[1])+abs(P[2])+abs(P[3]))+k; return m-r,m+r
def region(B,C,n,note=None):
    """hint of a region: (cnt, recs, cnt', recs') or None"""
    TU,ST=ck.TU,ck.STEP; T=TU//n; F=sorted(ck.annulus(C),key=idx); no=[l for l in F if ck.noarc(B,C,l)]; X=[l for l in F if l not in set(no)]; rec={}; rg={}
    for l in X:
        f0=math.atan2(-l[1]*math.sqrt(3),-l[0]) if l!=(0,0) else 0; a0=round(f0/(2*math.pi)*NAH); v={}
        for sg in (-1,1):
            h=ck.hend(B,C,l,sg)
            if h:
                k=ck.end(B,C,l,h[0],h[1],sg)
                if k is not None and k<T//4: v[sg]=[h[0],h[1],k]
        if len(v)==2 and ranges(v[-1])[1]<=ranges(v[1])[0]:
            s=0 if min(v[-1][0],v[1][0])>=NAH//4 else NAH
            for w in v.values(): w[0]+=s
            rec[l]=(1,v); rg[l]=ranges(v[-1])+ranges(v[1]); continue
        def srch(d,test):
            i=1
            while i<NAH//4 and not test(a0+d*i): i*=2
            if i>=NAH//4: return None
            lo,hi=i//2,i
            while hi-lo>1:
                m=(lo+hi)//2
                if test(a0+d*m): hi=m
                else: lo=m
            return a0+d*hi
        o=[srch(d,lambda a:ck.outside(B,C,l,a) and ck.side(B,C,l,a)==d) for d in (-1,1)]
        if None in o: print('no outer angle',l); return None
        inn=[a for a in range(o[0],o[1]+1,max(1,(o[1]-o[0])//24)) if ck.inside(B,C,l,a)]; s=0 if o[0]>=NAH//4 else NAH; il,ir=(inn[0],inn[-1]) if inn else (o[1],o[0])
        rec[l]=(2 if inn else 3,[o[0]+s,il+s,ir+s,o[1]+s]); rg[l]=tuple(ST*(w+s) for w in (o[0],il if inn else o[1],ir if inn else o[0],o[1]))
    pos={l:i for i,l in enumerate(X)}; fl={l:[0,0] for l in X}; ptr={l:[511]*3 for l in X}; cnt=[0,0,0]
    for a in X:
        for d in range(3):
            b=(a[0]+DIR[d][0],a[1]+DIR[d][1])
            if b not in pos: continue
            ptr[a][d]=pos[b]; ra,rb=rg[a],rg[b]; ca,cb=ra[0]+ra[3],rb[0]+rb[3]
            if cb+TU<ca: rb=tuple(v+TU for v in rb)
            elif ca+TU<cb: ra=tuple(v+TU for v in ra)
            if ra[3]<=rb[0] or rb[3]<=ra[0]: cnt[0]+=1; continue
            if rec[a][0]==1==rec[b][0]:
                if ra[1]<=rb[0] and rb[1]<=ra[2] and ra[3]<=rb[2] and not fl[a][0] and not fl[b][1]: fl[a][0]=d+1; fl[b][1]=d+4; cnt[1]+=1; continue
                if rb[1]<=ra[0] and ra[1]<=rb[2] and rb[3]<=ra[2] and not fl[b][0] and not fl[a][1]: fl[b][0]=d+4; fl[a][1]=d+1; cnt[1]+=1; continue
            cnt[2]+=1
    H=0; R=[]
    for l in X:
        kd,v=rec[l]; h=idx(l)|kd<<14|fl[l][0]<<16|fl[l][1]<<19|ptr[l][0]<<22|ptr[l][1]<<31|ptr[l][2]<<40
        if kd==1: h|=hrec(v[-1][0],v[-1][1],0)<<49|hrec(v[1][0],v[1][1],0)<<174
        else: h|=v[0]<<49|v[1]<<62|v[2]<<75|v[3]<<88
        R.append(h)
    if note is not None: note.update(arcs=len(X),regular=sum(rec[l][0]==1 for l in X),none=len(no),disjoint=cnt[0],cancel=cnt[1],lens=cnt[2])
    return len(X),sum(h<<(320*i) for i,h in enumerate(R)),len(no),sum(idx(l)<<(14*i) for i,l in enumerate(no))
def regL(h): return f'⟨{h[0]}, {h[1]:#x}, {h[2]}, {h[3]:#x}⟩'
def head(n,w,C,extra=''): return ['import Solutions.Sigma15.NumS','set_option maxRecDepth 1000000','set_option exponentiation.threshold 100000','namespace SigmaFifteen.Num',f'def tab : ℕ := {table():#x}',f'def F : Fmt := mkFmt {n} {w}',f'def C : Cell := {cellL(C)}',f'def AN : ℕ := {ann(C):#x}',extra]
