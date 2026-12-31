"""files.py : Lean files of the last layer (NumGrid.lean): bins of a grid, cells of distances, coefficients of the rule, blocks of pairs. Run from the folder `fifteen`:
  ./py exact/int/files.py bins nu ns                      G<nu>_<ns>.lean : the grid g, its bins and their pieces, volOK
  ./py exact/int/files.py cell NAME r0 r1 n nu ns DB      <NAME>.lean : strings of the cell [r0, r1], N in all bins, D in the bands (of the rule) below DB
      r0, r1 as u<integer>: exactly, unit 2^-28 (needed for blocks)
  ./py exact/int/files.py set NAME n nu ns DBx DBy far|all    coefficients of the rule for cells with D below DBx, DBy (far: products with K >= 0 dropped)
  ./py exact/int/files.py pair NAME SET CELL,.. CELL,..   all pairs of a block: tables (smallest ones that pass, evaluated by Lean), the checks, one theorem per pair
  ./py exact/int/files.py block NAME SET CELL,.. CELL,..  all pairs of a rectangle of distances against one table at its four corners: one theorem
  ./py exact/int/files.py set1 NAME n nu ns DB            coefficients for one partner
  ./py exact/int/files.py one NAME SET1 CELL,..           the bound of one partner on cells
The modules go to Solutions/Sigma15/Ex of the workspace. env UH: largest half width of a piece in table angles, SR: pieces on top of each other (more pieces per bin: smaller errors, no more products), EY: largest error of the box of a cut piece, BASE=SR_UH (for bins): other pieces for the grid with these SR, UH; its cells may be paired with those of the grid, sets come from the grid. Everything decided is decided by Lean; the numbers here are hints."""
import copy,sys,os,subprocess,re,time,pickle; sys.path[:0]=['exact/int']; import gen2,gen_bin as gb,gen_edge as ge,gen_col as gc,gen_bin2 as G2,gen,ck; from cellfile import STORE
from concurrent.futures import ProcessPoolExecutor; from fractions import Fraction
sys.set_int_max_str_digits(0); W=os.path.expanduser('~/claude/prove2me_workspace'); X=W+'/Solutions/Sigma15/Ex/'; os.makedirs(X,exist_ok=True); L0=12; PROC=int(os.environ.get('PROC','6'))
OPT=['set_option maxRecDepth 1000000','set_option exponentiation.threshold 200000','set_option autoImplicit false']+(['set_option Elab.async false','set_option profiler true','set_option profiler.threshold 1'] if 'PROF' in os.environ else [])
def lean(p): return subprocess.run(['lake','env','lean',p],cwd=W,capture_output=True,text=True,env=dict(os.environ,LEAN_PRIORITY='8')).stdout
def build(m):
    t=time.time(); o=subprocess.run(['lake','build','Solutions.Sigma15.Ex.'+m],cwd=W,capture_output=True,text=True,env=dict(os.environ,LEAN_PRIORITY='8')).stdout; e=re.findall('error.*',o)
    T=[float(a)*(1 if u=='s' else .001) for a,u in re.findall(r'type checking took ([\d.]+)(m?s)',o)]; print(m,'build %.0f s,'%(time.time()-t),'%.0f kB,'%(os.path.getsize(X+m+'.lean')/1000),'kernel %.1f s'%sum(T) if T else '',[round(x,2) for x in sorted(T)[-5:]],'ERRORS' if e else 'ok',*[a[:300] for a in e[:4]],flush=True); return not e
def eva(imp,lines):
    p=f'/tmp/eva_{os.getpid()}.lean'; open(p,'w').write('\n'.join(imp+OPT[:3]+['open SigmaFifteen.Num','namespace SigmaFifteen.Num.Ev']+lines+['end SigmaFifteen.Num.Ev'])); return lean(p)
def write(m,imp,body,ns=None): open(X+m+'.lean','w').write('\n'.join(imp+OPT+[f'namespace SigmaFifteen.Num.{ns or m}']+body+[f'end SigmaFifteen.Num.{ns or m}'])+'\n')
IM=lambda *a:['import Solutions.Sigma15.'+x for x in a]
SR,UH=int(os.environ.get('SR','1')),int(os.environ.get('UH','4'))
def gn(nu,ns): return f'H{nu}_{ns}_{SR}_{UH}'
def bins(nu,ns):
    """[(l, j, Bin or None, bound of the area)], the same list for all programs"""
    w=256//nu; ld=36*ns; R=[]
    for l in range(L0*ns):
        for j in range(nu): B=gc.col(w*j,w*(j+1),l,ld,SR,min(UH,w//2),float(os.environ.get('EY','3e-4'))); R.append((l,j,B,gb.gapU(w*j,w*(j+1),ld+l,ld) if B is None else None))
    return R
def binfile(nu,ns):
    m=gn(nu,ns); R=bins(nu,ns); b=[]; V=[]; Bs=[]
    for l,j,B,v in R:
        if B is None: V.append((0,v)); continue
        V.append((B.V0,B.V1)); a,L,e=gc.args(B); Bs.append(f'{l}_{j}'); b+=[f'def B{l}_{j} : BinC := ⟨{l}, {j}, {L}, {B.ew}, {B.et}, {B.V0}, {B.V1}⟩',f'theorem c{l}_{j} : B{l}_{j}.chk tabV g = true := by decide +kernel']
    h='List.forall_mem_nil _'
    for x in reversed(Bs): h=f'List.forall_mem_cons.2 ⟨c{x}, {h}⟩'
    if 'BASE' in os.environ:
        G0=f"H{nu}_{ns}_{os.environ['BASE']}"; write(m,IM('NumColG','NumTabV','Ex.'+G0),[f'abbrev g : GridD := {G0}.g']+b); print(len(Bs),'bins',sum(len(B.L) for *_,B,_ in R if B),'pieces on the grid',G0); return build(m)
    write(m,IM('NumColG','NumTabV'),[f'def g : GridD := ⟨{L0}, {ns}, {36*ns}, {nu}, {256//nu}, [{", ".join(map(str,V))}]⟩']+b+[f'def Bs : List BinC := [{", ".join("B"+x for x in Bs)}]',f'theorem hBs : ∀ b ∈ Bs, b.chk tabV g = true := {h}','theorem vol : g.VolOK := volC_ok tabV_ok Bs hBs (by decide +kernel)']); print(len(Bs),'bins',sum(len(B.L) for *_,B,_ in R if B),'pieces'); return build(m)
def boxes(P): return gc.blobbox(P) if P.kind==2 else G2.boxes(P)
def hint(a):
    P,C,n,D=a; b,bM=boxes(P); s={}; h=gen2.region2(b,C,n,s); t={}; k=gen2.region2(bM,C,n,t) if D else None
    if h is None or D and k is None: print('no hints',P.uc,P.uh,P.la,P.ld,P.kind); return None
    return gen.regL(h),gen.regL(k) if D else None,s,t
def keys(R,ns,DB): return [(l,j,a) for l,j,B,_ in R if B for a in (1,0) if a==1 or l<DB*ns]
def cellfile(m,r0,r1,n,nu,ns,DB):
    C=ck.Cell(r0,r1); R=[x for x in bins(nu,ns) if x[2]]; J=[(P,C,n,l<DB*ns) for l,j,B,_ in R for P in B.L]; t=time.time()
    with ProcessPoolExecutor(PROC) as Q: H=iter(list(Q.map(hint,J)))
    h=[[next(H) for _ in B.L] for l,j,B,_ in R]; a=[x[2]['arcs'] for y in h for x in y]; print(m,len(R),'bins',len(J),'pieces; hints %.0f s,'%(time.time()-t),'arcs %.0f'%(sum(a)/len(a)),flush=True); G=gn(nu,ns)
    d=[f'def n : ℕ := {n}',f'def C : Cell := {gen.cellL(C)}',f'def AN : ℕ := {gen.ann(C):#x}']; H=[]
    for (l,j,B,_),y in zip(R,h): H.append([f'def h{l}_{j} : List RegH := [{", ".join(x[0] for x in y)}]']+([f'def m{l}_{j} : List RegH := [{", ".join(x[1] for x in y)}]'] if l<DB*ns else []))
    ev=d+[STORE,'def F : Fmt := mkFmt n 128','def e (b : BinC) : ℕ := b.ew * F.T / 1073741824 + 1','def LN (b : BinC) (h : List RegH) := (b.P.zip h).map fun x => (x.1.b, x.1.w, x.2)','def LM (b : BinC) (h : List RegH) := (b.P.zip h).map fun x => (x.1.bM, x.1.w, x.2)']
    for (l,j,B,_),y in zip(R,H):
        b=f'{G}.B{l}_{j}'; ev+=y+[f'#eval IO.println s!"({{piecesOK tabV C F AN (LN {b} h{l}_{j})}}, {{store F ((mixCS tabV C F (LN {b} h{l}_{j})).sharp F (e {b}) {b}.et)}})"']
        if l<DB*ns: ev+=[f'#eval IO.println s!"({{piecesOK tabV C F AN (LM {b} m{l}_{j})}}, {{store F (S4.diff F ((mixCS tabV C F (LM {b} m{l}_{j})).sharp F (e {b}) {b}.et) ((mixCS tabV C F (LN {b} h{l}_{j})).sharp F (e {b}) {b}.et))}})"']
    t=time.time(); o=eva(IM('Ex.'+G),ev); v=re.findall(r'\((true|false), (\d+)\)',o); K=keys(R,ns,DB); print('numbers %.0f s'%(time.time()-t),'wrong:',[k for k,x in zip(K,v) if x[0]!='true'],o[:600] if len(v)!=len(K) else '',flush=True)
    if len(v)!=len(K): return False
    S={k:int(x[1]) for k,x in zip(K,v)}; b=d+['theorem hn : fmtRC n = true := by decide +kernel',f'theorem hC : C.OK := cellRC_ok (rc := {C.rc}) (rho := {C.rho}) (by decide +kernel)','theorem hA : annOK C AN 16384 0 = true := by decide +kernel']; pf='.nil'; ty=lambda l,j,a,z: f'Stored n C ({G}.g.R ({l}, {j})) {a} {z} ∧ (S4.load (mkFmtS n 64) {z}).small (mkFmtS n 64) = true'
    for (l,j,B,_),y in zip(R,H):
        i=f'{l}_{j}'; b+=y+[f'def N{i} : ℕ := {S[l,j,1]:#x}']
        if l<DB*ns: b+=[f'def D{i} : ℕ := {S[l,j,0]:#x}',f'theorem s{i} : cellCD tabV n C AN {G}.B{i} h{i} m{i} N{i} D{i} = true := by decide +kernel',f'theorem t{i} : ({ty(l,j,1,"N"+i)}) ∧ ({ty(l,j,0,"D"+i)}) := cellCD_ok tabV_ok {G}.c{i} hC hn hA s{i}']
        else: b+=[f'theorem s{i} : cellCN tabV n C AN {G}.B{i} h{i} N{i} = true := by decide +kernel',f'theorem t{i} : {ty(l,j,1,"N"+i)} := cellCN_ok tabV_ok {G}.c{i} hC hn hA s{i}']
    for l,j,B,_ in reversed(R): i=f'{l}_{j}'; pf=f'.cons t{i}.1 (.cons t{i}.2 ({pf}))' if l<DB*ns else f'.cons t{i} ({pf})'
    b+=['def ks : List Key := ['+', '.join(f'(({l}, {j}), {a})' for l,j,a in K)+']','def S : List ℕ := ['+', '.join(f'{"DN"[a]}{l}_{j}' for l,j,a in K)+']',f'theorem ok : CellS n {G}.g C ks S := ⟨hC, {pf}⟩']
    write(m,IM('Ex.'+G),b); pickle.dump(dict(r0=r0,r1=r1,n=n,nu=nu,ns=ns,DB=DB,rc=C.rc,rho=C.rho,S=S,K=K),open(f'/tmp/{m}.pkl','wb')); return build(m)
KD=1<<20
def rule():
    """numbers of the rule: Kn[l][a][a'] = KD K, with 0 = D, 1 = N, and K1n"""
    import numpy as np; q=np.load('q15.npz')['q'].reshape(-1,6)[-12:]; r=lambda v:round(float(v)*KD); return [[[r(2*z[3]),r(2*z[3]+z[4])],[r(2*z[3]+z[4]),r(2*(z[3]+z[4]+z[5]))]] for z in q],[[r(z[1]+z[3]),r(z[1]+z[3]+z[2]+z[4]+z[5])] for z in q]
def setfile(m,n,nu,ns,DX,DY,far):
    Kn,K1=rule(); R=bins(nu,ns); G=gn(nu,ns); g=[x for x in R if x[2]]; kx,ky=keys(g,ns,DX),keys(g,ns,DY); ix,iy=[{k:i for i,k in enumerate(z)} for z in (kx,ky)]; T=[]; rest=0
    for l,j,B,v in R:
        for a in (0,1):
            for b in (0,1):
                k=Kn[l//ns][a][b]
                if B and (l,j,a) in ix and (l,j,b) in iy and not (far and k>=0) and k: T.append((l,j,a,b,k,B))
                else: rest+=max(0,-k)*(B.V1 if B else v)
    tot=sum(abs(k)*B.V1 for *_,k,B in T); ku=tot//(65536-len(T))+1; c=lambda k,B:f'⟨{"true" if k>0 else "false"}, {-(-abs(k)*B.V1//ku)}, {abs(k)*B.V0//ku if k>0 else 0}⟩'; o1=-(-7*2**32*n*rest//(2*ku)); assert sum(-(-abs(k)*B.V1//ku) for *_,k,B in T)<=65536
    Z='![' ; f=lambda M:'!['+', '.join(f'({v})' if v<0 else str(v) for v in M)+']'
    L=['def Kt : Fin 12 → Fin 2 → Fin 2 → ℤ := !['+', '.join('!['+', '.join(f(r) for r in k)+']' for k in Kn)+']','def Kn (l : ℕ) : Fin 2 → Fin 2 → ℤ := Kt (Fin.ofNat 12 l)']
    ksl=lambda K:'['+', '.join(f'(({l}, {j}), {a})' for l,j,a in K)+']'
    L+=[f'def n : ℕ := {n}',f'def ku : ℕ := {ku}',f"def o' : ℕ := {o1}",f'def kx : List Key := {ksl(kx)}',f'def ky : List Key := {ksl(ky)}','def Cs : List PairE := ['+', '.join(f'((({l}, {j}), {a}, {b}), {c(k,B)}, {ix[l,j,a]}, {iy[l,j,b]})' for l,j,a,b,k,B in T)+']',
        'def Cq : List (Coef × ℕ × ℕ) := ['+', '.join(f'({c(k,B)}, {ix[l,j,a]}, {iy[l,j,b]})' for l,j,a,b,k,B in T)+']','theorem hCq : Cs.map Prod.snd = Cq := rfl',f"theorem hS : SetOK {G}.g Kn n ku o' kx ky Cs := by decide +kernel",f'def o : ℕ := {(1<<60)}']
    write(m,IM('Ex.'+G),L); pickle.dump(dict(n=n,nu=nu,ns=ns,ku=ku,o1=o1,T=[(l,j,a,b,k,B.V0,B.V1) for l,j,a,b,k,B in T],rest=rest),open(f'/tmp/{m}.pkl','wb')); print(len(T),'products, not listed: %.2e of the whole'%(3.5*rest/max(tot,1)),'o1/2^60 = %.2e'%(o1/2**60)); return build(m)
MIN="""def mint (F : Fmt) (l p nn : ℕ) : ℕ := (List.range F.n).foldl (fun t i => t + ((l >>> (F.w*i)) % 2^F.w + 256 * ((p >>> (F.w*i)) % 2^F.w) - 256 * ((nn >>> (F.w*i)) % 2^F.w)) * 2^(F.w*i)) 0
def tabs (F : Fmt) (k o : ℕ) (Cs : List (Coef × ℕ × ℕ)) (SX SY : List ℕ) : List ℕ := (fun t : Prods => (fun l => [mint F l (t.p00 % F.BN) (t.n00 % F.BN), mint F l (t.p01 % F.BN) (t.n01 % F.BN), mint F l (t.p10 % F.BN) (t.n10 % F.BN), mint F l (t.p11 % F.BN) (t.n11 % F.BN)])
  ((t.l <<< 2) % F.BN + fmax F (t.c % F.BN) (rotD F (t.c % F.BN)) + o * F.J)) ((prodsG F k SX SY Cs Prods.zero).both F k)"""
def pairfile(m,s,cx,cy):
    q=pickle.load(open(f'/tmp/{s}.pkl','rb')); n=q['n']; k=n.bit_length()-1; IMP=IM('Ex.'+s,*['Ex.'+c for c in dict.fromkeys(cx+cy)]); G=gn(q['nu'],q['ns'])
    o=eva(IMP,[MIN,f'def F : Fmt := mkFmtS {n} 64']+[f"#eval IO.println s!\"{{tabs F {k} ({s}.o + {s}.o') {s}.Cq {a}.S {b}.S}}\"" for a in cx for b in cy]); v=[list(map(int,x.split(','))) for x in re.findall(r'^\[([\d, ]+)\]$',o,re.M)]
    if len(v)!=len(cx)*len(cy): print(o[:1000]); return False
    b=[f'def F : Fmt := mkFmtS {n} 64']; P=[(x,y) for x in cx for y in cy]; T={}
    for (x,y),t in zip(P,v): T[x,y]=t; b+=[f'def t_{x}_{y}_{i} : ℕ := {a:#x}' for i,a in enumerate(t)]
    ck_=lambda x,y:f"pairG F {k} {s}.Cq ({s}.o + {s}.o') {x}.S {y}.S "+' '.join(f't_{x}_{y}_{i}' for i in range(4))
    b+=['theorem all : ('+' && '.join(ck_(x,y) for x,y in P)+') = true := by decide +kernel']
    pf='all'; H=[]
    for i,(x,y) in enumerate(P):
        e='all'
        for _ in range(len(P)-1-i): e=f'(Bool.and_eq_true_iff.1 {e}).1'
        if i: e=f'(Bool.and_eq_true_iff.1 {e}).2'
        b.append(f"theorem h_{x}_{y} : {ck_(x,y)} = true := {e}")
        b.append(f"""theorem pair_{x}_{y} {{q : ℕ → Quad}} (hq : RuleIs {G}.g q {s}.Kn {KD}) {{κ : ℝ}} (hκ : 0 < κ) : PairB {G}.g q κ {KD} {s}.ku {n} {s}.o {x}.C {y}.C {' '.join(f't_{x}_{y}_{i}' for i in range(4))} :=
  pair_file (o' := {s}.o') (m := {k}) {G}.vol hq hκ (by decide +kernel) (by decide +kernel) (by decide +kernel) {s}.hCq {s}.hS {x}.ok {y}.ok h_{x}_{y}""")
    write(m,IMP,b); pickle.dump(T,open(f'/tmp/{m}.pkl','wb')); return build(m)
def blockfile(m,s,cx,cy,D=8):
    """all pairs of a rectangle of distances against one table given at its corners (NumBlk.lean); the cells must be equally long and adjacent, their number a power of two. Here the table is made from the pairs themselves: corner value = largest excess over all cells (a test; a real table comes from elsewhere)"""
    q=pickle.load(open(f'/tmp/{s}.pkl','rb')); n=q['n']; k=n.bit_length()-1; IMP=IM('NumBlk','Ex.'+s,*['Ex.'+c for c in dict.fromkeys(cx+cy)]); G=gn(q['nu'],q['ns'])
    def side(c):
        z=[pickle.load(open(f'/tmp/{x}.pkl','rb')) for x in c]; lo=[x['rc']-x['rho'] for x in z]; hi=[x['rc']+x['rho'] for x in z]; assert hi[:-1]==lo[1:] and (hi[-1]-lo[0])%256==0,(lo,hi); u=(hi[-1]-lo[0])//256; assert all((x-lo[0])%u==0 for x in lo+hi); return lo[0],u,[((a-lo[0])//u,(b-lo[0])//u) for a,b in zip(lo,hi)]
    R,u,ax=side(cx); S,v,ay=side(cy); o=eva(IMP,[MIN,f'def F : Fmt := mkFmtS {n} 64']+[f"#eval IO.println s!\"{{tabs F {k} ({s}.o + {s}.o') {s}.Cq {a}.S {b}.S}}\"" for a in cx for b in cy]); t=[list(map(int,x.split(','))) for x in re.findall(r'^\[([\d, ]+)\]$',o,re.M)]
    if len(t)!=len(cx)*len(cy): print(o[:1000]); return False
    M=(1<<64)-1; L=lambda a:[(a>>(64*i))&M for i in range(n)]; it=iter(t); A={(x,y):[L(a) for a in next(it)] for x in range(len(cx)) for y in range(len(cy))}; e,f=len(cx)-1,len(cy)-1; V=[]
    V=[[A[x*e,y*f][2*x+y][i]>>16 for i in range(n)] for x in (0,1) for y in (0,1)]; up=[0]*n
    for (x,y),w in A.items():
        for p in (0,1):
            for r in (0,1):
                a,b=ax[x][p],ay[y][r]
                for i in range(n): up[i]=max(up[i],-(-w[2*p+r][i]//65536)-((256-a)*(256-b)*V[0][i]+(256-a)*b*V[1][i]+a*(256-b)*V[2][i]+a*b*V[3][i])//65536)
    print('table over the largest corner excess, unit of the budget: mean %.4g'%(sum(up)/n*65536*4096/ (2**8*n*4096**2)*q['ku']*1e0))
    T=[sum((x+d+1)<<(64*i) for i,(x,d) in enumerate(zip(z,up))) for z in V]; bl=lambda c,a:'['+', '.join(f'⟨{x}.C, {p}, {r}, {x}.S⟩' for x,(p,r) in zip(c,a))+']'
    al=lambda c,X:f"theorem h{X} : ∀ c ∈ {X}, CellSP n {G}.g c.C {s}.k{X.lower()} c.S := "+''.join(f'List.forall_mem_cons.2 ⟨{x}.ok.toP, ' for x in c)+'List.forall_mem_nil _'+'⟩'*len(c)
    b=[f'def n : ℕ := {n}',f'def X : List BC := {bl(cx,ax)}',f'def Y : List BC := {bl(cy,ay)}',al(cx,'X'),al(cy,'Y'),f'theorem sX : sideB {R} {u} X = true ∧ ∀ c ∈ X, c.b ≤ 256 := by decide +kernel',f'theorem sY : sideB {S} {v} Y = true ∧ ∀ c ∈ Y, c.b ≤ 256 := by decide +kernel']+[f'def V{i} : ℕ := {a:#x}' for i,a in enumerate(T)]
    b+=[f"theorem all : blockG (mkFmtS {n} 64) {k} {s}.Cq ({s}.o + {s}.o') X Y V0 V1 V2 V3 = true := by decide +kernel",f"""theorem block {{q : ℕ → Quad}} (hq : RuleIs {G}.g q {s}.Kn {KD}) {{κ : ℝ}} (hκ : 0 < κ) : BlockB {G}.g q κ {KD} {s}.ku {n} {s}.o {R} {u} {S} {v} V0 V1 V2 V3 :=
  block_file (o' := {s}.o') (m := {k}) {G}.vol hq hκ (by decide +kernel) (by decide +kernel) (by decide +kernel) {s}.hCq {s}.hS hX hY sX.1 sY.1 sX.2 sY.2 all"""]
    write(m,IMP,b); return build(m)
def set1file(m,n,nu,ns,DX):
    """the coefficients of one partner; D bounded trivially where it is not stored and its coefficient is negative"""
    _,K1=rule(); R=bins(nu,ns); G=gn(nu,ns); g=[x for x in R if x[2]]; kx=keys(g,ns,DX); ix={k:i for i,k in enumerate(kx)}; T=[]; rest=0
    for l,j,B,v in R:
        for a in (0,1):
            k=K1[l//ns][a]
            if B and (l,j,a) in ix and k: T.append((l,j,a,k,B))
            else: rest+=max(0,-k)*(B.V1 if B else v)
    tot=sum(abs(k)*B.V1 for *_,k,B in T); ku=tot//(1<<40)+1; c=lambda k,B:f'⟨{"true" if k>0 else "false"}, {-(-abs(k)*B.V1//ku)}, {abs(k)*B.V0//ku if k>0 else 0}⟩'; o1=-(-4096*n*rest//ku); f=lambda M:'!['+', '.join(f'({v})' if v<0 else str(v) for v in M)+']'
    L=['def Kt : Fin 12 → Fin 2 → ℤ := !['+', '.join(f(k) for k in K1)+']','def Kn (l : ℕ) : Fin 2 → ℤ := Kt (Fin.ofNat 12 l)',f'def n : ℕ := {n}',f'def ku : ℕ := {ku}',f"def o' : ℕ := {o1}",'def kx : List Key := ['+', '.join(f'(({l}, {j}), {a})' for l,j,a in kx)+']',
       'def Cs : List (Key × Coef × ℕ) := ['+', '.join(f'((({l}, {j}), {a}), {c(k,B)}, {ix[l,j,a]})' for l,j,a,k,B in T)+']','def Cq : List (Coef × ℕ) := ['+', '.join(f'({c(k,B)}, {ix[l,j,a]})' for l,j,a,k,B in T)+']','theorem hCq : Cs.map Prod.snd = Cq := rfl',f"theorem hS : SetOK1 {G}.g Kn n ku o' kx Cs := by decide +kernel",f'def o : ℕ := {1<<70}']
    write(m,IM('Ex.'+G),L); pickle.dump(dict(n=n,nu=nu,ns=ns,ku=ku,o1=o1),open(f'/tmp/{m}.pkl','wb')); print(len(T),'strings, not listed: %.2e of the whole'%(rest/tot)); return build(m)
def onefile(m,s,cx):
    q=pickle.load(open(f'/tmp/{s}.pkl','rb')); n=q['n']; IMP=IM('Ex.'+s,*['Ex.'+c for c in cx]); G=gn(q['nu'],q['ns'])
    o=eva(IMP,['def f (F : Fmt) (o : ℕ) (Cs : List (Coef × ℕ)) (SX : List ℕ) : ℕ × ℕ := (fun t => (t.1 + o - t.2.2.1, t.2.1 + o - t.2.2.2)) (oneSum F (Cs.map fun x => (x.1, S4.load F (nth SX x.2))) (0, 0, 0, 0))']+[f"#eval IO.println s!\"{{f (mkFmtS {n} 64) ({s}.o + {s}.o') {s}.Cq {a}.S}}\"" for a in cx]); v=re.findall(r'\((\d+), (\d+)\)',o); b=[]
    if len(v)!=len(cx): print(o[:1000]); return False
    for x,(a,c) in zip(cx,v): b+=[f"theorem h_{x} : oneG (mkFmtS {n} 64) {s}.Cq ({s}.o + {s}.o') {x}.S {a} {c} = true := by decide +kernel",f"""theorem one_{x} {{q : ℕ → Quad}} (hq : RuleIs1 {G}.g q {s}.Kn {KD}) {{κ : ℝ}} (hκ : 0 < κ) : OneB {G}.g q κ {KD} {s}.ku {n} {s}.o {x}.C {a} {c} :=
  one_file (o' := {s}.o') {G}.vol hq hκ (by decide +kernel) {s}.hCq {s}.hS {x}.ok h_{x}"""]
    write(m,IMP,b); pickle.dump(v,open(f'/tmp/{m}.pkl','wb')); return build(m)
if __name__=='__main__':
    a=sys.argv; c=a[1]
    ok=binfile(int(a[2]),int(a[3])) if c=='bins' else cellfile(a[2],*[int(x[1:]) if x[0]=='u' else float(x) for x in a[3:5]],*map(int,a[5:9])) if c=='cell' else setfile(a[2],*map(int,a[3:8]),a[8]=='far') if c=='set' else set1file(a[2],*map(int,a[3:7])) if c=='set1' else onefile(a[2],a[3],a[4].split(',')) if c=='one' else blockfile(a[2],a[3],a[4].split(','),a[5].split(',')) if c=='block' else pairfile(a[2],a[3],a[4].split(','),a[5].split(','))
    sys.exit(not ok)
