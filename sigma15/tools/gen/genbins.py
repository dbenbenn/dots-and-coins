"""genbins.py nu ns SR UH OUT.bin [EY] (from `fifteen`, python -O; environment FINE, default 64, PROC): the bins of a grid with the geometry in FINE times the directions of the table (FiS.lean), as signed 64-bit words for FiDec.lean:
for every bin l j ew et V0 V1 np, for every piece kind uc uh la lb v0 v1 w, box, box of the directions, k c m0 m1 et ex exM, number of coefficients, coefficients. Box: 6 coefficients (1, x, y, xx, xy, yy) of Yx, Yy, Q, then a1 a2 q2 eY eq."""
import sys,os,re,struct,time; sys.path[:0]=['exact/int']; import ck; FI=int(os.environ.get('FINE','64')); ck.NA*=FI; ck.TU=0; ck.STEP=round(2*ck.math.pi*2**40/ck.NA)
import gen_col as gc; from concurrent.futures import ProcessPoolExecutor
sys.set_int_max_str_digits(0); M=1<<3360; SH=(0,1120,1280,2240,2400,2560); assert not __debug__,'python -O'
def co(z):          # coefficients of a packed polynomial
    r=[]; z0=z
    if z>=M//2: z-=M
    for i,s in enumerate(SH):
        w=(SH[i+1] if i<5 else 3360)-s; v=(z>>s)&((1<<w)-1); v-=(1<<w) if v>>(w-1) else 0; r.append(v); z-=v<<s
    if z: raise ValueError('other coefficients')
    if sum(v<<s for v,s in zip(r,SH))%M!=z0: raise ValueError('pack')
    return r
def box(t):
    a=[int(x,0) for x in re.findall(r'0x[0-9a-f]+|\d+',t)]; X,Y,NX,NY,a1,a2,eY,Q,q2,eq=a; x,y,q=co(X),co(Y),co(Q)
    if [-v for v in x]!=co(NX) or [-v for v in y]!=co(NY): raise ValueError('sign')
    return x+y+q+[a1,a2,q2,eY,eq]
# areas as in FiS.arU, arD: the width is a factor, so that thin pieces have small relative errors
def _ar(p,uh,l,ld):
    S=ck.STEP; c0,c1=ck.trig(p)[0],ck.trig(p+2*uh)[0]; K=1<<60; Xl=2*uh*uh*(S-1)**2//3145728; Xh=2*uh*uh*(S+1)**2//3145728+1; E=(Xh*uh*(S+1)>>40)+1
    A=((K-Xl+E)<<56)//((c0-1)*(c1-1))+1; D=((K-Xh-E)<<56)//((c0+1)*(c1+1)); return max(0,uh*(S-1)*(D*ld-l*K))//(ld*K),max(0,uh*(S+1)*(A*ld-l*K))//(ld*K)+1
g=gc.g; W0=g.weights
def ab(p,q,uh,l,ld): return _ar(p,uh,l,ld) if l<=ld or g.levD(l,ld)+1<=g.secD(p) else (g.gapD(p,q,l,ld),g.gapU(p,q,l,ld))
gc.ab=ab
def keep(L):                # bin2 drops pieces of weight 0; then the pieces do not fill the bin
    W0(L)
    for P in L: P.w=max(P.w,1)
g.weights=keep
def col(a0,a1,l,ld,sr,uh,ey,WMIN=16):
    """gen_col.col without dropped pieces: the thin columns at the first directions (edge of the hexagon just above the lower level) are one blob of weight at least WMIN / 65536, so that the relative error of the weights stays small"""
    B=gc.G.bin2(a0,a1,l,ld,sr,uh,ey)
    if B is None: return None
    B.a0,B.a1,B.ld=a0,a1,ld*gc.G.FN; B.la,B.lb=B.ld+l*gc.G.FN,B.ld+(l+1)*gc.G.FN; L=sorted(B.L,key=lambda P:(P.uc,P.la))
    for P in L:
        if P.kind==2: P.v0,P.v1=gc.area(P)
        if P.kind==1: P.v0,P.v1=_ar(P.uc-P.uh,P.uh,P.la,P.ld)
        P.H="⟨0, 0, 0, 0, 0, 0, 0, []⟩"
    V=sum(P.v1 for P in L); s=0; i=0; p0=L[0].uc-L[0].uh; q=p0
    while i<len(L) and (s*65536<WMIN*V or L[i].uc+L[i].uh==q): s+=L[i].v0; q=L[i].uc+L[i].uh; i+=1
    if i>1 and (L[0].v0<1 or L[0].v1*65536<WMIN*V): P=gc.G.P2(2,p0,q,B.la,B.lb,B.ld); P.v0,P.v1=gc.area(P); P.H=L[0].H; L=[P]+L[i:]
    by={(P.uc,P.uh,P.lb):P for P in L if P.kind==0}
    for P in L:             # tiny blob at the upper level, above a full piece: the cut goes down until the blob has a weight
        F=by.get((P.uc,P.uh,P.la)) if P.kind==2 else None
        while F and P.v0*65536<8*V and P.la-(P.lb-P.la)-2>F.la+(F.lb-F.la)//4: P.la-=P.lb-P.la+1; P.v0,P.v1=gc.area(P); F.lb=P.la; x=(F.lb-F.la)*F.uh; F.v0,F.v1=x*(ck.STEP-1)//F.ld,-(-x*(ck.STEP+1)//F.ld)
    if any(P.v0<1 for P in L): raise ValueError('area',a0,a1,l,ld,[(P.kind,P.uc,P.uh,P.la,P.lb,P.v0,P.v1) for P in L if P.v0<1])
    B.L=L; W0(L)
    for P in L:
        if P.w==0: P.w=1; max(L,key=lambda P:P.w).w-=1
    gc.finish(B)
    if not gc.geo(B): raise ValueError('geo',a0,a1,l,ld)
    return B
def one(a):
    nu,ns,SR,UH,EY,l,j=a; w=256*FI//nu; B=col(w*j,w*(j+1),l,36*ns,SR,min(UH*FI,w//2),EY)
    if B is None: return b'',0,0
    o=[l,j,B.ew,B.et,B.V0,B.V1,len(B.L)]
    for p in B.L:
        b,bM,H=gc.boxes(p); h=[int(x) for x in re.findall(r'\d+',H.split('[')[0])]; nu_=[(int(v) if k=='ofNat' else -int(v)-1) for k,v in re.findall(r'\.(ofNat|negSucc) (\d+)',H)]
        o+=[p.kind,p.uc,p.uh,p.la,p.lb if p.kind!=1 else 0,p.v0,p.v1,p.w]+box(b)+box(bM)+h+[len(nu_)]+nu_
    return struct.pack('<%dq'%len(o),*o),B.ew/2**30,B.et/2**30
if __name__=='__main__':
    nu,ns,SR,UH=map(int,sys.argv[1:5]); EY=float(sys.argv[6]) if len(sys.argv)>6 else 3e-6; t=time.time()
    with ProcessPoolExecutor(int(os.environ.get('PROC','4'))) as Q: R=list(Q.map(one,[(nu,ns,SR,UH,EY,l,j) for l in range(12*ns) for j in range(nu)],chunksize=16))
    S=[r[0] for r in R]; open(sys.argv[5],'wb').write(b''.join(S)); print(nu,ns,SR,UH,EY,'bins',sum(map(bool,S)),'bytes',sum(map(len,S)),'errors of the weights: total variation %.1e, relative %.3f'%(max(r[1] for r in R),max(r[2] for r in R)),'%.0f s'%(time.time()-t))
