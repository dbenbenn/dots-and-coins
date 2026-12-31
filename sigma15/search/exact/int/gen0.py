"""gen0.py : hints of a region on the first cell of distances (NumZS.lean): the two ends of the arc of the origin, six neighbors.
Test: ./py exact/int/gen0.py rc rho n uc uh la lb ld   (from the folder fifteen; compares with brute force at p = 0+, 1/2, 1)"""
import sys,os; sys.path[:0]=['exact/int']; from gen import *
NBL=((2,0),(-2,0),(1,1),(-1,-1),(-1,1),(1,-1))
def hend0(B,rc,rho,sgn):
    v={}
    for x in (-1,0,1):
        for y in (-1,0,1):
            for z in (-1,0,1):
                q,X,Y=[(p[0]+p[1]*x+p[2]*y+p[4]*x*x+p[5]*x*y+p[6]*y*y)/ck.ONE for p in (B.q,B.Yx,B.Yy)]; v[x,y,z]=(math.atan2(Y,X)+sgn*math.acos((rc+rho*z)/ck.ONE/(2*q)))*2**40
    P=[sum(w*k[i] for k,w in v.items())/18 for i in range(3)]; D=[w-sum(P[i]*k[i] for i in range(3)) for k,w in v.items()]; b=(max(D)+min(D))/2; a=ck.rnd(b/ck.STEP); return a,[ck.rnd((b-a*ck.STEP)/4096)]+[ck.rnd(x/4096) for x in P]
def nb0(B,rp,l):
    """smallest m with nbOK, and the hint"""
    lx,j=l; N=lx*lx+3*j*j; T=ck.add(ck.cst(N<<56),ck.sm(-2,ck.add(ck.sm(lx*ck.ONE,B.Yx),ck.sm(j*ck.S3,B.Yy)))); L=(27*rp//10+4*B.eY+5)<<28; best=None
    for ax in (0,1):
        c,cx,cy,xx,xy,yy=(T[0],T[1],T[2],T[4],T[5],T[6]) if ax==0 else (T[0],T[2],T[1],T[6],T[5],T[4])
        for s in (1,-1):
            A=c-s*cx+xx-abs(cy-s*xy)-abs(yy); Bb=s*cx-2*xx-abs(xy); D=xx
            ok=lambda m:(L<<38)<(A<<38)+(Bb*m<<19)+D*m*m and ((D<=0 and L<A+2*Bb+4*D) or (D>=0 and (Bb<<19)+2*D*m>=0))
            if not ok(1<<20): continue
            lo,hi=-1,1<<20
            while hi-lo>1:
                m=(lo+hi)//2
                if ok(m): hi=m
                else: lo=m
            if best is None or hi<best[0]: best=(hi,hi<<2|(s<0)<<1|ax)
    return best or (1<<20,1<<22)
def strip0(rp,uh,v0): return ck.cdiv(9*rp*uh*(ck.STEP+1),1280*v0)          # smallest m with stripOK
def region0(B,rc,rho,note=None):
    """hs, he, hints of nearOK, m"""
    nb=[nb0(B,rc+rho,l) for l in NBL]
    s,e=hend0(B,rc,rho,-1),hend0(B,rc,rho,1); t=ck.NA if s[0]<ck.NA//4 else 0
    if note is not None: note.update(charge=sum(v[0] for v in nb)/2**20,nb=[v[0]/2**20 for v in nb])
    return hrec(s[0]+t,s[1],0),hrec(e[0]+t,e[1],0),sum(v[1]<<(24*i) for i,v in enumerate(nb)),sum(v[0] for v in nb)
if __name__=='__main__':
    import subprocess,re,numpy as np
    a=list(map(int,sys.argv[1:9])); rc,rho,n,uc,uh,la,lb,ld=a; W=os.path.expanduser('~/claude/prove2me_workspace'); B=ck.Box(uc,uh,la/ld,lb/ld); nt={}; H=region0(B,rc,rho,nt); sys.argv=['x']+['1']*6
    import truth as t
    L=['import Solutions.Sigma15.NumZS','namespace SigmaFifteen.Num',f'def tab : ℕ := {table():#x}',f'def b : Box := {boxL(B)}',f'def C := mkCell {rc} {rho}',f'def F := mkFmt {n} 128',f'def hs := {H[0]}',f'def he := {H[1]}',f'def nb := {H[2]}',f'def m := {H[3]}','def lanes (x : ℕ) : List ℕ := (List.range F.n).map fun i => (x >>> (128*i)) % 2^128','def S := region0 tab b C F hs he m',
       '#eval (nearOK b C nb m && region0OK tab b C F hs he m, s4OK F S, endK0 tab b C 0 hs, endK0 tab b C 1 he, chg0 F m)',*[f'#eval IO.println (toString (lanes S.{v}))' for v in ('m0','m1','dl','rs')],'set_option profiler true','theorem p1 : nearOK b C nb m && region0OK tab b C F hs he m = true := by decide +kernel']
    p='/tmp/Z0_'+'_'.join(map(str,a))+'.lean'; open(p,'w').write('\n'.join(L)); o=subprocess.run(['lake','env','lean',p],cwd=W,capture_output=True,text=True,env=dict(os.environ,LEAN_PRIORITY='8')).stdout
    print(a,nt,o.split('\n')[0][:300],re.findall('type checking took.*',o),re.findall('error.*',o)[:3]); m0,m1,dl,rs=[np.array(eval(v),dtype=float)/(ck.TU//n) for v in re.findall(r'\[[^\]]*\]',o)[:4]]; tol=dl+np.roll(dl,1)+rs; print('sums dl %.3f rs %.3f, largest rs %.4f'%(dl.sum(),rs.sum(),rs.max()))
    for q in (1e-6,.5,1):
        x=t.truth(B,((1-q)*(rc-rho)+q*(rc+rho))/ck.ONE,n,la/ld,lb/ld); e=abs(x-((1-q)*m0+q*m1))-tol; k=int(e.argmax()); print('p',q,'max excess %.5f at %d: true %.3f string %.3f tol %.4f'%(e[k],k,x[k],(1-q)*m0[k]+q*m1[k],tol[k]))
