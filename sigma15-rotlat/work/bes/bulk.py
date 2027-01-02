"""bulk.py: the scans of E and J (part D) for all cells of allow.json, one set of Lean modules per group of neighboring cells.

  bulk.py init RUN --allow allow.json --series DIR [--group 20] [--only K:lo:hi ...] [--interp]
        writes RUN/src (data, cells), RUN/lib (oleans of the program, core Lean only), RUN/libbes.so, RUN/cfg.json, RUN/bulk.py
        Again with other --only: adds groups (whole ones; names by position in allow.json). The program is frozen with the first init.
  bulk.py run RUN [-j 4]       measures the steps (Diag), writes the plan, compiles all scan modules; needs only `lean` and RUN (no repo, no Mathlib).
        Resumable: what is compiled is skipped, an old plan is kept. A part that is refused is repaired: its refused blocks get half the step.
  bulk.py join RUN             in the workspace (Mathlib, BesO): fields of the groups and RUN/src/BkJoin.lean with
        `SigmaFifteen.Bes.Bk.bounds (hypotheses of part C) : FarBounds 452854 473170 493487 50463 cE cJ`
  bulk.py status RUN

Series files in DIR (K = E or J, z any decimal notation, the nearest within 6e-6 is taken):
  pair-K-z.txt   first line `0 0 c0`, then `N m c`, unit 2^-24 (shell N = 3 a^2 + b^2)
  wd-K-z.txt     waves of part C: first line `P0`, then `a b m C D`, unit 2^-30; they are grouped, rounded to 2^-24, and the constant is raised by the rounding (BesW.wdOK)
"""
import sys,os,re,json,math,time,shutil,subprocess,argparse,threading,hashlib,concurrent.futures as cf
HERE=os.path.dirname(os.path.abspath(__file__)); WS=os.path.expanduser('~/claude/prove2me_workspace'); PRE='Solutions/Sigma15R/'
CORE=['OneBd','OneCore','OneCoreB','OneSumC','OneSumDat','BesC']
OPT='set_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
SEC=240                                     # aimed length of a part, seconds
# ---------------------------------------------------------------- data
def enc(v):
    v+=56**7//2; assert 0<=v<56**7; s=''
    for _ in range(7): s+=chr(36+v%56); v//=56
    return s
def rdiv(a,b): return (2*a+b)//(2*b)
def load(D,K):
    r=[]
    for f in os.listdir(D):
        m=re.fullmatch(r'(pair|wd)-%s-([0-9.]+)\.txt'%K,f)
        if m: r.append((float(m[2]),m[1],os.path.join(D,f)))
    return sorted(r)
def read(kind,fn):
    """constant (2^-24) and {(N,m): c}"""
    L=[tuple(map(int,l.split())) for l in open(fn) if l.strip()]
    if kind=='pair':
        assert L[0][:2]==(0,0) and len(L[0])==3; d={}
        for N,m,c in L[1:]: assert N>=4; d[N,m]=d.get((N,m),0)+c
        return L[0][2],d
    P0,=L[0]; G={}
    for a,b,m,C,D in L[1:]:
        N=3*a*a+b*b
        if N==0: assert m>=1 or C==0,'a constant must be in P0'
        else: G[N,m]=G.get((N,m),0)+C
    d={k:rdiv(v,64) for k,v in G.items()}; err=sum(abs(v-64*d[k]) for k,v in G.items())
    p=-((-(P0*1000+83*err))//64000); return p,d
def node(S,z,interp,cache={}):
    k=(id(S),z)
    if k in cache: return cache[k]
    b=min(S,key=lambda t:(abs(t[0]-z),t[1]=='pair'))
    if abs(b[0]-z)<=6e-6: r=read(b[1],b[2])
    else:
        lo=[t for t in S if t[0]<z]; hi=[t for t in S if t[0]>z]
        if not interp or not lo or not hi or hi[0][0]-lo[-1][0]>.011: raise SystemExit('no series for z = %r (nearest file %s)'%(z,b[2]))
        (p,d),(q,e)=read(*lo[-1][1:]),read(*hi[0][1:]); w=(z-lo[-1][0])/(hi[0][0]-lo[-1][0])
        r=(math.ceil(p+w*(q-p)),{k:round(d.get(k,0)*(1-w)+e.get(k,0)*w) for k in set(d)|set(e)})
    cache[k]=r; return r
up=lambda v:math.ceil(v*65536-1e-9)
zi=lambda v:round(v*2**28)
def groups(cells,n):
    """runs of cells with common ends, cut into equal pieces of about n"""
    runs=[]
    for c in cells:
        if runs and zi(runs[-1][-1][1])==zi(c[0]): runs[-1].append(c)
        else: runs.append([c])
    out=[]
    for r in runs:
        k=max(1,math.ceil(len(r)/n-.15)); q=[len(r)*i//k for i in range(k+1)]; out+=[r[a:b] for a,b in zip(q,q[1:])]
    return out
def init(a):
    R=a.run; os.makedirs(R+'/src',exist_ok=True); os.makedirs(R+'/log',exist_ok=True); os.makedirs(R+'/lib/'+PRE,exist_ok=True)
    A=json.load(open(a.cells or a.allow)); al={K:[[zi(l),zi(h),up(t)] for l,h,t in sorted(A[K])] for K in 'EJ'}; f=R+'/cfg.json'; plan=json.load(open(R+'/plan.json')) if os.path.exists(R+'/plan.json') else None
    cfg=json.load(open(f)) if os.path.exists(f) else dict(al,groups=[],group=a.group); old={g['name']:g for g in cfg['groups']}
    if cfg['group']!=a.group: raise SystemExit('RUN has other groups')
    if {K:cfg[K] for K in 'EJ'}!=al:
        if not a.cells: raise SystemExit('RUN belongs to another allow.json')
        cfg.update(al); ok={(K,zi(g[0][0]),zi(g[-1][1]),len(g)):K+str(i) for K in 'EJ' for i,g in enumerate(groups(sorted(A[K]),a.group))}   # other cells in use: groups that are still the same keep name and proofs
        for n in [n for n,g in old.items() if ok.get((g['K'],zi(g['z'][0]),zi(g['z'][-1]),g['cells']))!=n]: print('group',n,'has other cells now: init it again'); del old[n]
    for K in 'EJ':
        C=sorted(A[K]); only=[o.split(':') for o in a.only or []]
        S=load(a.series,K)
        for gi,g in enumerate(groups(C,a.group)):
            if only and not all(any(k==K and float(l)-1e-9<=c[0] and c[1]<=float(h)+1e-9 for k,l,h in only) for c in g): continue   # whole groups only; the name is the position among all groups
            name=K+str(gi); zs=[g[0][0]]+[c[1] for c in g]; D=[node(S,z,a.interp) for z in zs]
            ts=[min(up(t) for i,(_,_,t) in enumerate(g) if j in (i,i+1)) for j in range(len(zs))]
            Ns=sorted({N for _,d in D for N,_ in d}); NM=max(m for _,d in D for _,m in d); assert NM<=60
            s='import BkCom\n'+OPT+'namespace SigmaFifteen.Bes.Bk.%s\n/-! group %s: z from %s to %s, %d cells -/\n'%(name,name,zs[0],zs[-1],len(g))
            s+='def NM : Nat := %d\ndef Ns : List Nat := %s\n/-- constants of the nodes, unit `2^-24` -/\ndef p : List Int := %s\n'%(NM,Ns,[p for p,_ in D])
            s+='/-- cells: first node, ends (`2^-28`), bound (`2^-16`) -/\ndef cl : List (Nat × Nat × Nat × Int) := %s\n/-- bounds at the nodes -/\ndef ts : List Int := %s\n'%('['+', '.join('(%d, %d, %d, %d)'%(i,zi(l),zi(h),up(t)) for i,(l,h,t) in enumerate(g))+']',ts)
            for i,(_,d) in enumerate(D): s+='def A%d : Array Int := decS "%s"\n'%(i,''.join(enc(d.get((N,m),0)) for N in Ns for m in range(NM+1)))
            s+='def A : Array (Array Int) := #[%s]\ndef P : Pr := mkPr NM Ns p A\nend SigmaFifteen.Bes.Bk.%s\n'%(','.join('A%d'%i for i in range(len(D))),name)
            X=R+'/src/BkDat_%s.lean'%name
            if os.path.exists(X) and open(X).read()!=s and plan and plan.pop(name,None): print(name,'has new series: new plan'); put(R+'/plan.json',json.dumps(plan))
            put(X,s); old[name]=({'name':name,'K':K,'cells':len(g),'nodes':len(zs),'z':[zs[0],zs[-1]],'shells':len(Ns)})
            print(name,'z',zs[0],'..',zs[-1],len(g),'cells',len(Ns),'shells',NM,'modes')
    put(R+'/src/BkCom.lean','import Solutions.Sigma15R.BesC\nimport Solutions.Sigma15R.OneSumDat\n'+OPT+'''namespace SigmaFifteen.Bes.Bk
/-- the series of one far partner, rounded to `2^-24` -/
def OSc : On := mkOn (rnd0 8 FarR.OneB.Sm.c0S FarR.OneB.Sm.lS) (rnd 8 FarR.OneB.Sm.lS)
end SigmaFifteen.Bes.Bk
''')
    cfg['groups']=sorted(old.values(),key=lambda g:(g['K'],int(g['name'][1:]))); put(f,json.dumps(cfg))
    if not os.path.exists(R+'/lib.id') or a.relib:          # the program is frozen with the first init: compiled parts hold only for the program they were made with
        for x in os.listdir(R+'/lib'):
            if x.startswith('Bk'): os.remove(R+'/lib/'+x)
        for x in CORE: shutil.copy2(WS+'/.lake/build/lib/lean/'+PRE+x+'.olean',R+'/lib/'+PRE)
        shutil.copy2(a.so,R+'/libbes.so'); put(R+'/lib.id',libhash(R))
    frozen(R)
    if a.sb and not (plan and 'Sb' in plan):
        if libhash(a.sb)!=libhash(R): raise SystemExit('%s was made with another program'%a.sb)
        p=json.load(open(a.sb+'/plan.json'))['Sb']; X=['BkCom','BkSb','BkDiagS']+['BkB_'+q['id'] for q in p['parts']]
        for x in X:
            for d,e in (('src','lean'),('log','log'),('lib','olean')): shutil.copy2('%s/%s/%s.%s'%(a.sb,d,x,e),R+'/'+d)
        if not os.path.exists(R+'/plan.json'): put(R+'/plan.json',json.dumps({'Sb':p}))
    shutil.copy2(WS+'/lean-toolchain',R); shutil.copy2(os.path.abspath(__file__),R+'/bulk.py')
def libhash(R):
    h=hashlib.sha256()
    for f in ['lib/'+PRE+x+'.olean' for x in CORE]+['libbes.so']: h.update(open(R+'/'+f,'rb').read())
    return h.hexdigest()
def frozen(R):
    """the program in RUN is the one of the first init and that of the workspace"""
    if open(R+'/lib.id').read()!=libhash(R): raise SystemExit('the program in RUN was changed (lib.id)')
    d=[x for x in CORE if open(R+'/lib/'+PRE+x+'.olean','rb').read()!=open(WS+'/.lake/build/lib/lean/'+PRE+x+'.olean','rb').read()]
    if d: raise SystemExit('the workspace has another program than RUN: %s'%d)
def put(f,s):
    """writes only what changed, so that finished modules stay finished"""
    if os.path.exists(f) and open(f).read()==s: return
    open(f+'.new','w').write(s); os.replace(f+'.new',f)
# ---------------------------------------------------------------- compiling
class Run:
    def __init__(s,R,j): s.R=os.path.abspath(R); s.cfg=json.load(open(s.R+'/cfg.json')); s.j=j; s.lock=threading.Lock(); s.t0=time.time(); s.env=None
    def say(s,*a): print(time.strftime('%H:%M:%S'),*a,flush=True)
    def lean(s,X,deps=(),ws=False,force=False):
        """compiles src/X.lean unless its olean is newer than the source and the oleans of deps; returns (ok, output)"""
        src='%s/src/%s.lean'%(s.R,X); ol='%s/lib/%s.olean'%(s.R,X); lg='%s/log/%s.log'%(s.R,X); mt=os.path.getmtime
        if not force and os.path.exists(ol) and all(mt(ol)>=mt(f) for f in [src]+['%s/lib/%s.olean'%(s.R,d) for d in deps]): return True,open(lg).read()
        e=dict(os.environ,LEAN_PATH=s.R+'/lib',LEAN_NUM_THREADS='1')
        if ws: e['LEAN_PATH']=s.wspath()+':'+s.R+'/lib'
        t=time.time(); r=subprocess.run(['lean','--load-dynlib=%s/libbes.so'%s.R,'-R',s.R+'/src','-o',ol+'.new',src],cwd=s.R,env=e,capture_output=True,text=True); out=r.stdout+r.stderr
        open(lg,'w').write(out+'\n-- %.1f s, exit %d\n'%(time.time()-t,r.returncode)); ok=r.returncode==0 and 'error' not in out
        if ok: os.replace(ol+'.new',ol)
        elif os.path.exists(ol+'.new'): os.remove(ol+'.new')
        s.say(X,'ok' if ok else 'FAILED','%.0f s'%(time.time()-t)); return ok,out
    def wspath(s):
        if not s.env: s.env=subprocess.run(['lake','env','printenv','LEAN_PATH'],cwd=WS,capture_output=True,text=True,check=True).stdout.strip()
        # the workspace first: its oleans of the program are the same files
        return s.env
    def need(s,X,deps=(),ws=False):
        ok,o=s.lean(X,deps,ws)
        if not ok: raise SystemExit('%s failed:\n%s'%(X,o[:3000]))
        return o
    def pool(s,f,l):
        with cf.ThreadPoolExecutor(s.j) as ex: return list(ex.map(f,l))
# ---------------------------------------------------------------- one partner beyond R
RK=[56,58,60,62,64,66,68,70,72,74,76,78,80,85,90,95,100,110,120,135,150,175,200,250,300,400,500,700,1000,1500,2000,3000,4000,6000,8000]; RL=13000
DIAGS='''import BkCom
'''+OPT+'''namespace SigmaFifteen.Bes.Bk
/-- largest value on `[a, b]`, step `2^-g` -/
def mxS (tb : Array (Int × Int)) (a b g : Nat) : Int := Id.run do
  let mut m := -(2 ^ 60)
  for i in [0 : (b - a) * 2 ^ g + 1] do m := max m (valO tb OSc g (a * 2 ^ g + i))
  return m
def RK : List Nat := %s
#eval do for (a, b) in RK.zip (RK.drop 1 ++ [%d]) do IO.println s!"S {a} {mxS tab a b (if a < 100 then 9 else if a < 200 then 8 else if a < 1000 then 7 else 6)}"
#eval IO.println s!"D {OSc.dd} {(OSc.c0 * 2 ^ 80 + Int.ofNat (evO OSc * wf %d 0)) / 2 ^ 88 + 1}"
end SigmaFifteen.Bes.Bk
'''
def isq(x): return math.isqrt(x)+2
def loss(dd,p,e):
    """BesC.loss at the start p of a block (upper estimate)"""
    q=4*p*2**e-2**e; w=isq(2**(80+e+2)//q); return dd*w//2**(2*e+13)+1
def planS(r):
    out=r.need('BkDiagS',['BkCom']); m={int(a):int(v) for a,v in re.findall(r'S (\d+) (-?\d+)',out)}; dd,tl=map(int,re.search(r'D (\d+) (-?\d+)',out).groups())
    T=[]; t=tl; bl=[]
    for R,Q in reversed(list(zip(RK,RK[1:]+[RL]))):
        t=max(t,-((-m[R])//2**14)+(1000 if R<100 else 700)); T.insert(0,[R,t]); w=1 if R<120 else 5 if R<1000 else 50; l=[]
        for a in range(R,Q,w):
            e=next(e for e in range(3,13) if loss(dd,a,e)*5//4<=t*2**14-m[R]); l.append([t,e,a*2**e,min(w,Q-a)*2**e])
        bl=l+bl
    return {'T':T,'tail':tl,'R1':RL,'kind':'S','blocks':bl,'ms':[.4]*len(bl)}
# ---------------------------------------------------------------- pairs
DIAG='''import BkSb
import BkDat_%(g)s
'''+OPT+'''namespace SigmaFifteen.Bes.Bk.%(g)s
def a0 : Nat := %(a0)d
def X : Pre := mkPre P a0
def T14 : List Int := ts.map (· * 2 ^ 14)
/-- the bound of the farther partner used from `R` on -/
def sb (R : Nat) : Int := %(sb)s
/-- a loss with a reserve: a quarter, and `.06 √(60 / R)` for what the samples miss (less for the finest steps, which are taken only where there is little room; a wrong guess is repaired) -/
def ls (dd R e : Nat) : Int := Int.ofNat (loss dd (wf (4 * (R * 2 ^ e) - 2 ^ e) (e + 2)) e * 5 / 4 + (if e ≤ 8 then 64000000 else if e = 9 then 32000000 else if e = 10 then 12000000 else 5000000) * 32 / isq (17 * R))
/-- largest values at the nodes in `[R, R + w]`, the series of the nearer partner included -/
def mx (R w M : Nat) : List Int := Id.run do
  let mut m := List.replicate P.n (-(2 ^ 60) : Int)
  for i in [0 : M] do
    let j := R * 1024 + (i * 633 %% 1024) * w
    match valsP P X 10 j with
    | some v => let s := valO X.tb OSc 10 j; m := List.zipWith (fun a l => max a (s + l.foldl max (-(2 ^ 60)))) m v
    | none => m := m.map fun _ => 2 ^ 60
  return m
/-- least exponent of a step that leaves the reserve (99: none) -/
def need (R : Nat) (m : List Int) : Nat := ((List.range 10).map (· + 3)).find? (fun e => (List.zip m (T14.zip P.dd)).all fun a => a.1 + sb R * 2 ^ 14 + ls (OSc.dd + a.2.2) R e ≤ a.2.1) |>.getD 99
def smp (w : Nat) : Nat := if w ≤ 1 then 48 else 24
def pcs (a b w : Nat) : List (Nat × Nat) := (List.range ((b - a) / w)).map fun i => (a + i * w, w)
def tl : Nat := ((List.range 400).map fun i => 1000 + 50 * i).find? (fun R => tailP P OSc %(k)d ts 0 R) |>.getD 0
def pieces : List (Nat × Nat) := pcs 56 120 1 ++ pcs 120 200 2 ++ pcs 200 1000 5 ++ pcs 1000 (if tl < 2000 then tl else 2000) 10 ++ pcs 2000 (tl / 20 * 20 + 20) 20
#eval IO.println s!"tail {tl}"
#eval show IO Unit from do
  let t0 ← IO.monoMsNow
  for (R, w) in pieces do IO.println s!"P {R} {w} {need R (mx R w (smp w))}"
  IO.println s!"ms {((← IO.monoMsNow) - t0).toFloat / (isum (pieces.map (smp ·.2))).toFloat}"
%(joint)send SigmaFifteen.Bes.Bk.%(g)s
'''
JOINT='''/-- the joint scan at one distance with the loss of the step `2^-e` -/
def okJ (S : STab) (R j : Nat) (v : List (List Int)) (e : Nat) : Bool :=
  cells X S (j <<< 30) 8 (valO X.tb OSc 10 j) v (cl.map fun c => ⟨c.1, c.2.1 * 2 ^ 12, (c.2.2.1 - c.2.1) * 2 ^ 11, c.2.2.2 * 2 ^ 14 - ls (2 * OSc.dd + max (P.dd.getD c.1 0) (P.dd.getD (c.1 + 1) 0)) R e⟩)
def needJ (R M : Nat) : Nat := Id.run do
  let k0 := (4 * R - 1) * 256; let S := mkS X.tb OSc 10 k0 (6 * 1024) (Int.ofNat (loss OSc.dd (wf k0 10) 10))
  let mut e := 5
  for i in [0 : M] do
    let j := R * 1024 + i * 633 % 1024
    match valsP P X 10 j with
    | some v => e := (((List.range 8).map (· + 5)).find? fun f => e ≤ f && okJ S R j v f).getD 99
    | none => e := 99
  return e
/-- the joint scan may have to reach the last place where the separate one has hardly any room -/
def lastJ : Nat :=
  let f := fun (l : List (Nat × Nat)) (e : Nat) => (l.filter fun (a : Nat × Nat) => e ≤ need a.1 (mx a.1 a.2 24)).map fun (a : Nat × Nat) => a.1 + a.2
  (f (pcs 56 120 1) 8 ++ f (pcs 120 200 2) 10).foldl max 56
#eval do for (R, _) in pcs 56 lastJ 1 do IO.println s!"J {R} {needJ R 48}"
'''
def planG(r,g,Sb):
    n=g['name']; o=r.need('BkDiag_'+n,['BkSb','BkDat_'+n]); tail=int(re.search(r'tail (\d+)',o)[1]); ms=float(re.search(r'ms ([\d.]+)',o)[1])
    P=[tuple(map(int,x)) for x in re.findall(r'P (\d+) (\d+) (\d+)',o)]; J=[tuple(map(int,x)) for x in re.findall(r'J (\d+) (\d+)',o)]
    if not tail: raise SystemExit(n+': no tail radius below 21000')
    sb=lambda R:0 if g['K']=='E' else [t for q,t in Sb['T'] if q<=R][-1]
    msJ=ms+.4*g['cells']; cP=lambda e:1e12 if e>12 else ms*2**e*(30 if e>=10 else 1);   # a fine step of a separate scan means hardly any room: rather joint
    cJ=lambda e:1e12 if e>12 else msJ*2**e+2500
    # joint scan on [56, 56 + k], separate beyond
    rest=lambda k:[x for x in P if x[0]>=56+k]; ends={x[0] for x in P}     # the joint scan must end where a piece of the separate one begins
    best=min((k for k in range(len(J)+1) if 56+k in ends),key=lambda k:sum(cJ(e) for _,e in J[:k])+sum(cP(e)*w for _,w,e in rest(k)))
    bJ=[]; 
    for R,e in J[:best]:
        if bJ and bJ[-1][0]==e and bJ[-1][2]<4*2**e: bJ[-1][2]+=2**e
        else: bJ.append([e,R*2**e,2**e])
    bad=[(R,'joint') for R,e in J[:best] if e>12]+[(R,'separate') for R,_,e in rest(best) if e>12]
    if bad: raise SystemExit('%s: no step works at r = %s (the allowance is too small there or the bound is not good enough)'%(n,bad[:10]))
    L=[{'kind':'J','blocks':bJ,'ms':[msJ]*len(bJ)}] if bJ else []
    L+=[{'kind':'P' if g['K']=='E' else 'B','blocks':[[sb(R),e,R*2**e,w*2**e] for R,w,e in rest(best)],'ms':[ms]*len(rest(best))}]
    return {'R1':P[-1][0]+P[-1][1],'R2':56+best,'scans':L}
def cut(name,sc):
    """parts of about SEC seconds"""
    P=[]; c=0
    for b,ms in zip(sc['blocks'],sc['ms']):
        t=b[-1]*ms/1000+(2.5 if sc['kind']=='J' else .05)
        if not P or c+t>SEC*1.3 or (c>SEC): P.append({'id':'%s_%s%d'%(name,sc['kind'],len(P)),'kind':sc['kind'],'blocks':[],'est':0}); c=0
        P[-1]['blocks'].append(b); c+=t; P[-1]['est']=round(c)
    return P
FUN={'S':'blkO OSc b.1 b.2.1 b.2.2.1 b.2.2.2','P':'blkP P OSc 0 b.1 ts b.2.1 b.2.2.1 b.2.2.2','B':'blkP P OSc 248 b.1 ts b.2.1 b.2.2.1 b.2.2.2','J':'blkJ P OSc cl b.1 8 10 b.2.1 b.2.2'}
def blk(r,g,q,test=False):
    """the module of a part (or the test which blocks are refused)"""
    ns='SigmaFifteen.Bes.Bk'+('.'+g if g!='Sb' else ''); ty='Nat × Nat × Nat' if q['kind']=='J' else 'Int × Nat × Nat × Nat'
    s='import BkCom\n'+('' if g=='Sb' else 'import BkDat_%s\n'%g)+OPT+'namespace %s\ndef b_%s : List (%s) := [%s]\n'%(ns,q['id'],ty,', '.join('('+', '.join(map(str,b))+')' for b in q['blocks']))
    s+=('#eval b_%s.map fun b => %s\n' if test else 'theorem ok_%s : (b_%s.all fun b => %s) = true := by native_decide\n')%((q['id'],FUN[q['kind']]) if test else (q['id'],q['id'],FUN[q['kind']]))
    return s+'end %s\n'%ns
def longer(p,g,q,r0):
    """the joint scan of this group goes on to the first block of `q` (the first separate part) that starts at a whole distance >= r0; the new joint part, or None"""
    if [x for x in p['parts'] if x['kind']=='B'][0] is not q: return None
    R=next((b[2]>>b[1] for b in q['blocks'] if b[2]%2**b[1]==0 and b[2]>>b[1]>=r0),None)
    if R is None: return None
    J=[x for x in p['parts'] if x['kind']=='J']; n={'id':'%s_J%d'%(g,len(J)),'kind':'J','blocks':[[8,k*256,256] for k in range(p['R2'],R)],'est':9*(R-p['R2'])}
    q['blocks']=[b for b in q['blocks'] if b[2]>=R<<b[1]]; p['parts'].insert(len(J),n); p['R2']=R; return n
def do_part(r,plan,g,q):
    X='BkB_'+q['id']; deps=['BkCom']+([] if g=='Sb' else ['BkDat_'+g])
    known={}                                # blocks that passed
    for k in range(10):
        put('%s/src/%s.lean'%(r.R,X),blk(r,g,q)); ok,o=r.lean(X,deps)
        if ok: return True
        if 'is false' not in o: r.say(X,'stopped by an error, not by a refused block:',o[:600]); return False
        put('%s/src/BkT_%s.lean'%(r.R,q['id']),blk(r,g,dict(q,blocks=[b for b in q['blocks'] if str(b) not in known]),True)); o=r.lean('BkT_'+q['id'],deps,force=True)[1]; v=re.findall(r'\b(true|false)\b',o); v=[known.get(str(b)) or v.pop(0) if str(b) in known or v else '' for b in q['blocks']]
        if '' in v or 'false' not in v: r.say(X,'refused, but the test of its blocks says',v); return False
        i=0 if q["kind"]=="J" else 1; w=[]                # place of the step exponent
        low=[b for b,a in zip(q['blocks'],v) if a!='true' and b[i]>=12]
        if low and q['kind']=='B':              # hardly any room for separate maxima there: the joint scan takes over
            with r.lock:
                m=max((b[2]+b[3])/2**b[1] for b in low); n=longer(plan[g],g,q,m+8) or longer(plan[g],g,q,m)   # near the end of the part: just beyond the last such block
                if n: put(r.R+'/plan.json',json.dumps(plan))
            if n:
                r.say(X,'block',low[-1],'is refused at the smallest step: joint scan to',plan[g]['R2'],'instead, new part',n['id'])
                if not do_part(r,plan,g,n): return False
                continue
        for b,a in zip(q['blocks'],v):
            if a=='true': w.append(b); known[str(b)]='true'
            else:
                h=b[-1]
                if b[i]>=12: r.say(X,'block',b,'is refused at the smallest step'); return False
                b=b[:]; b[i]+=1; b[i+1]*=2; w+=[b[:-1]+[h],b[:i+1]+[b[i+1]+h,h]]
        r.say(X,v.count('false'),'refused blocks get half the step')
        with r.lock: q['blocks']=w; q['repaired']=q.get('repaired',0)+1; put(r.R+'/plan.json',json.dumps(plan))
    return False
def sbmod(Sb): return 'import BkCom\n'+OPT+'namespace SigmaFifteen.Bes.Bk\n/-- the series of one partner is at most `t / 2^16` from `R` on -/\ndef T : List (Nat × Int) := [%s]\nend SigmaFifteen.Bes.Bk\n'%', '.join('(%d, %d)'%tuple(x) for x in Sb['T'])
def run(a):
    r=Run(a.run,a.j); R=r.R; pf=R+'/plan.json'; plan=json.load(open(pf)) if os.path.exists(pf) else {}
    for g in a.replan or []: plan.pop(g,None)
    r.need('BkCom')
    if 'Sb' not in plan:
        put(R+'/src/BkDiagS.lean',DIAGS%(RK,RL,RL)); plan['Sb']=planS(r); plan['Sb']['parts']=cut('Sb',plan['Sb']); put(pf,json.dumps(plan))
    put(R+'/src/BkSb.lean',sbmod(plan['Sb'])); r.need('BkSb',['BkCom'])
    G=r.cfg['groups']; r.pool(lambda g:r.need('BkDat_'+g['name'],['BkCom']),G)
    def pg(g):
        n=g['name']
        if n in plan: return
        E=g['K']=='E'; put(R+'/src/BkDiag_%s.lean'%n,DIAG%{'g':n,'a0':0 if E else 248,'k':1 if E else 2,'sb':'0' if E else '((T.filter (·.1 ≤ R)).getLast?.map (·.2)).getD (2 ^ 40)','joint':'' if E else JOINT})
        try: p=planG(r,g,plan['Sb'])
        except SystemExit as x: r.say(x); return str(x)
        p['parts']=[q for sc in p.pop('scans') for q in cut(n,sc)]
        with r.lock: plan[n]=p; put(pf,json.dumps(plan))
        r.say('plan',n,'joint to',p['R2'],'tail',p['R1'],len(p['parts']),'parts, estimated %.0f min'%(sum(q['est'] for q in p['parts'])/60))
    bad=[x for x in r.pool(pg,G) if x]
    if a.plan: return
    todo=[(n,q) for n,p in plan.items() for q in p['parts']]; todo.sort(key=lambda t:-t[1]['est'])
    r.say(len(todo),'parts, estimated %.1f thread hours'%(sum(q['est'] for _,q in todo)/3600))
    def one(t):
        ok=do_part(r,plan,*t)
        with r.lock: r.done=getattr(r,'done',0)+1; r.say('%d of %d parts'%(r.done,len(todo)))
        return ok
    ok=r.pool(one,todo); f=[q['id'] for (_,q),o in zip(todo,ok) if not o]
    r.say('done in %.1f min;'%((time.time()-r.t0)/60),'FAILED: %s %s'%(f,bad) if f or bad else 'all parts are proved')
    if f or bad: sys.exit(1)
# ---------------------------------------------------------------- joining
def app(l,f): return f(l[0]) if len(l)==1 else '(%s) ++ (%s)'%(f(l[0]),app(l[1:],f))
def al2(l): return 'ok_'+l[0] if len(l)==1 else 'all2 ok_%s (%s)'%(l[0],al2(l[1:]))
HEAD='import Solutions.Sigma15R.BesO\n'
def join(a):
    r=Run(a.run,a.j); R=r.R; frozen(R); plan=json.load(open(R+'/plan.json')); G=r.cfg['groups']
    for K in 'EJ': assert sum(g['cells'] for g in G if g['K']==K)==len(r.cfg[K]),'not all groups of %s are in this run'%K
    miss=[q['id'] for p in plan.values() for q in p['parts'] if not os.path.exists(R+'/lib/BkB_%s.olean'%q['id'])]+[g['name'] for g in G if g['name'] not in plan]
    if miss: raise SystemExit('not proved yet: %s'%miss)
    # one partner: bounds from R_k on
    p=plan['Sb']; T=p['T']; B=[tuple(b) for q in p['parts'] for b in q['blocks']]
    s=HEAD+'import BkSb\n'+''.join('import BkB_%s\n'%q['id'] for q in p['parts'])+OPT+'open SigmaFifteen.FarR\nnamespace SigmaFifteen.Bes.Bk\n'
    s+='def bSb : List (ℤ × ℕ × ℕ × ℕ) := %s\n'%app([q['id'] for q in p['parts']],lambda x:'b_'+x)
    s+='theorem okSb : (bSb.all fun b => blkO OS b.1 b.2.1 b.2.2.1 b.2.2.2) = true := %s\n'%al2([q['id'] for q in p['parts']])
    s+='''/-- the blocks with the bound `t` inside `[R, R']` -/
def sel (R R' : ℕ) (t : ℤ) : List (ℕ × ℕ × ℕ) := (bSb.filter fun b => b.1 == t && decide (R * 2 ^ b.2.1 ≤ b.2.2.1) && decide (b.2.2.1 < R' * 2 ^ b.2.1)).map Prod.snd
theorem sel_ok (R R' : ℕ) (t : ℤ) : ((sel R R' t).all fun b => blkO OS t b.1 b.2.1 b.2.2) = true := List.all_eq_true.2 fun b hb => by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hc
  simp only [Bool.and_eq_true, beq_iff_eq] at h2
  have h := List.all_eq_true.1 okSb c h1
  rw [h2.1.1] at h; exact h
'''
    s+='theorem s%d : ∀ r : ℝ, ((%d : ℕ) : ℝ) ≤ r → SS r ≤ (%d : ℤ) / 2 ^ 16 := sb_tail (by native_decide)\n'%(p['R1'],p['R1'],p['tail']); nx=(p['R1'],p['tail'])
    for q,t in reversed(T):
        s+="theorem s%d : ∀ r : ℝ, ((%d : ℕ) : ℝ) ≤ r → SS r ≤ (%d : ℤ) / 2 ^ 16 := sb_step (bl := sel %d %d %d) s%d (by decide) (by native_decide) (sel_ok _ _ _)\n"%(q,q,t,q,nx[0],t,nx[0]); nx=(q,t)
    s+='/-- **bounds of one partner beyond `R`** -/\ntheorem sbT : SbT T := %sSbT.nil%s\nend SigmaFifteen.Bes.Bk\n'%(''.join('SbT.cons (' for _ in T),''.join(') s%d'%q for q,_ in reversed(T)))
    put(R+'/src/BkFSb.lean',s); r.need('BkFSb',['BkSb']+['BkB_'+q['id'] for q in p['parts']],True)
    def fld(g):
        n=g['name']; p=plan[n]; E=g['K']=='E'; d=[q['id'] for q in p['parts']]
        s=HEAD+('' if E else 'import BkFSb\n')+'import BkDat_%s\n'%n+''.join('import BkB_%s\n'%x for x in d)+OPT+'open SigmaFifteen.FarR\nnamespace SigmaFifteen.Bes.Bk.%s\n'%n
        def lst(nm,ids,ty,f): return '' .join(['def %s : List (%s) := %s\n'%(nm,ty,app(ids,lambda x:'b_'+x) if ids else '[]'),'theorem %s_ok : (%s.all fun b => %s) = true := %s\n'%(nm,nm,f,al2(ids) if ids else 'rfl')])
        s+='theorem cells : cellsOK A.size ts cl = true := by native_decide\n'
        if E:
            s+=lst('bl',d,'ℤ × ℕ × ℕ × ℕ','blkP (mkPr NM Ns p A) OS 0 b.1 ts b.2.1 b.2.2.1 b.2.2.2')
            s+='''theorem bl0 : (bl.all fun b => b.1 == 0) = true := by native_decide
theorem blE : ((bl.map Prod.snd).all fun b => blkP (mkPr NM Ns p A) OS 0 0 ts b.1 b.2.1 b.2.2) = true := List.all_eq_true.2 fun b hb => by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
  have h := List.all_eq_true.1 bl_ok c hc
  rw [beq_iff_eq.1 (List.all_eq_true.1 bl0 c hc)] at h; exact h
/-- **the cells of this group of E**, from the inequalities of part C -/
theorem fld (h : HypE NM Ns p A cl) : FldE (cl.map Prod.snd) := groupE (ts := ts) (R1 := %d) (bl := bl.map Prod.snd) (by native_decide) cells (by native_decide) blE (by native_decide) h
'''%p['R1']
        else:
            s+=lst('bJ',[q['id'] for q in p['parts'] if q['kind']=='J'],'ℕ × ℕ × ℕ','blkJ (mkPr NM Ns p A) OS cl b.1 8 10 b.2.1 b.2.2')+lst('bS',[q['id'] for q in p['parts'] if q['kind']=='B'],'ℤ × ℕ × ℕ × ℕ','blkP (mkPr NM Ns p A) OS 248 b.1 ts b.2.1 b.2.2.1 b.2.2.2')
            s+='/-- **the cells of this group of J**, from the inequalities of part C -/\ntheorem fld (h : HypJ NM Ns p A cl) : FldJ (cl.map Prod.snd) := groupJ (ts := ts) (R2 := %d) (R1 := %d) (bJ := bJ) (bS := bS) (by native_decide) cells sbT (by native_decide) (by native_decide) bJ_ok bS_ok (by native_decide) (by native_decide) h\n'%(p['R2'],p['R1'])
        put(R+'/src/BkF_%s.lean'%n,s+'end SigmaFifteen.Bes.Bk.%s\n'%n); r.need('BkF_'+n,['BkDat_'+n]+([] if E else ['BkFSb'])+['BkB_'+x for x in d],True)
    r.pool(fld,G); s=HEAD+''.join('import BkF_%s\n'%g['name'] for g in G)+OPT+'open SigmaFifteen.FarR\nnamespace SigmaFifteen.Bes.Bk\n'
    for K in 'EJ':
        l=[g['name'] for g in G if g['K']==K]; s+='/-- all cells of %s, as `mkfar.py` writes them -/\ndef c%s : List (ℕ × ℕ × ℤ) := [%s]\n'%(K,K,', '.join('(%d, %d, %d)'%tuple(c) for c in r.cfg[K]))
        t='Fld%s.nil'%K; u='[]'
        for x in reversed(l): t='(%s.fld h%s).app (%s)'%(x,x,t); u='%s.cl.map Prod.snd ++ (%s)'%(x,u)
        s+='theorem eq%s : %s = c%s := rfl\ntheorem join%s %s : Fld%s c%s := by rw [← eq%s]; exact %s\n'%(K,u,K,K,' '.join('(h%s : Hyp%s %s.NM %s.Ns %s.p %s.A %s.cl)'%((x,K)+(x,)*5) for x in l),K,K,K,t)
    hy=lambda K:[g['name'] for g in G if g['K']==K]
    s+='/-- **the far bounds for all cells**, from the inequalities of part C at the nodes of the groups -/\ntheorem bounds %s : FarBounds 452854 473170 493487 50463 cE cJ := far_join (joinE %s) (joinJ %s)\nend SigmaFifteen.Bes.Bk\n#print axioms SigmaFifteen.Bes.Bk.bounds\n'%(' '.join('(h%s : Hyp%s %s.NM %s.Ns %s.p %s.A %s.cl)'%((x,x[0])+(x,)*5) for x in hy('E')+hy('J')),' '.join('h'+x for x in hy('E')),' '.join('h'+x for x in hy('J')))
    put(R+'/src/BkJoin.lean',s); o=r.need('BkJoin',['BkF_'+g['name'] for g in G],True)
    ax=set(re.findall(r'[\w.]+',o.split('axioms:')[1].split(']')[0])) if 'axioms:' in o else {o}
    r.say('BkJoin: axioms',sorted(x for x in ax if 'native_decide' not in x),'and',sum('native_decide' in x for x in ax),'native_decide equations')
def status(a):
    R=a.run; plan=json.load(open(R+'/plan.json')); 
    for n,p in plan.items():
        d=[q for q in p['parts'] if os.path.exists(R+'/lib/BkB_%s.olean'%q['id'])]; print(n,'%d of %d parts'%(len(d),len(p['parts'])),'estimated %.0f min'%(sum(q['est'] for q in p['parts'])/60),'repaired %d'%sum(q.get('repaired',0) for q in p['parts']),*(['joint to %d'%p['R2']] if 'R2' in p else []),'tail',p['R1'])
A=argparse.ArgumentParser(description=__doc__,formatter_class=argparse.RawDescriptionHelpFormatter); S=A.add_subparsers(dest='cmd',required=True)
x=S.add_parser('init'); x.add_argument('run'); x.add_argument('--allow',required=True); x.add_argument('--cells',help='the z cells in use (data/zcells.json) instead of those of allow.json'); x.add_argument('--series',required=True); x.add_argument('--group',type=int,default=20); x.add_argument('--only',action='append'); x.add_argument('--interp',action='store_true'); x.add_argument('--relib',action='store_true',help='take the present program; all compiled parts are lost'); x.add_argument('--so',default='/tmp/libbes.so'); x.add_argument('--sb',metavar='RUN',help='take the bounds of one partner from this finished run (they do not depend on the series of part C)')
for c in ('run','join','status'):
    x=S.add_parser(c); x.add_argument('run'); x.add_argument('-j',type=int,default=4)
    if c=='run': x.add_argument('--plan',action='store_true',help='stop after the plan'); x.add_argument('--replan',action='append',metavar='G',help='make the plan of this group anew')
if __name__=='__main__': a=A.parse_args(); globals()[a.cmd](a)
