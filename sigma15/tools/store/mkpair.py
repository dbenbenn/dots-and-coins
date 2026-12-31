"""mkpair.py : Lean files of pairs (Sto/StoG `fileB`, theorem StoH `file_ok`) for a store directory.
setup(D, name, grid, kn, k, U, ku, K, form) : module SetNAME, the bins and the program's setup for 2^k angle cells, strings on K 2^k tiles
pairs(D, name, setup, extra, XC, YC, cells, f) : module PairNAME for the T cells `cells` (c, c'); every part is a side, cut into cells of distances of width at most f h0; An entry (c, -1) is the strip q <= Y 0 along the cell c, computed from s1 on (its ends divide [s1, Y0]), (-1, -1) the corner. EXTRA > 0 raises the whole table by EXTRA: REHEARSAL, the theorem then speaks of that table only."""
import json,numpy as np
HEAD='''set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
'''
def setup(D,name,grid='F8_1',kn='FS',k=11,U=2048,ku=22792823552,K=4,form='false',der='fun _ => false',oX='{}',oY='{}'):      # oX, oY : options of the strings (SxPHalf `Opt`), e.g. '⟨4, 10, 300⟩' = parts, halvings, tolerance; der: bins with strings of the derivative, for the A forms 'fun b => decide (b.l < 3 * g.ns)'; ku for bins with FINE = 64
    open(D+'/src/Set%s.lean'%name,'w').write(f'''import Solutions.Sigma15.StoK
import Grid{grid}
{HEAD}namespace SigmaFifteen.Sto.Set{name}
open Num Pr Sx
def g : GridD := Grid{grid}.g
def V : Array (ℕ × ℕ) := g.arr
def der : BinC → Bool := {der}
def L : List (BinC × Bool) := Grid{grid}.Bs.map fun b => (b, der b)
def B : List (Bb × Bool) := toB L
def ks : List Key := keysB B
def ZR : Setup × List Src := mkSetup {k} {U} {ku} (g.L * g.ns) g.A g.ns (arV0 V g.A) (arV1 V g.A) {kn}.Kn ks {form}
def Z : Setup := ZR.1
def E : Env := ⟨tabV, g.L * g.ns, g.A, g.ns, arV1 V g.A, {kn}.Kn, {K}, B, B, ZR.2, ZR.2, {oX}, {oY}⟩
def o : ℕ := 2 ^ 60
@[noinline] def zB : Bool := Z.ok (g.L * g.ns) g.A g.ns (arV0 V g.A) (arV1 V g.A) {kn}.Kn && keysOK V g.A (g.L * g.ns) ks
theorem zB_ok : zB = true := by native_decide
theorem e1 : E.n1 = g.L * g.ns := rfl
theorem e2 : E.n2 = g.A := rfl
theorem e3 : E.ns = g.ns := rfl
theorem e4 : E.V1 = arV1 V g.A := rfl
theorem e5 : E.Kn = {kn}.Kn := rfl
theorem e6 : E.tab = tabV := rfl
theorem eB : E.B = B := by simp only [E]
theorem eB' : E.B' = B := by simp only [E]
theorem gL : g.L = 12 := rfl
theorem gd : g.bd = One.b15 := by funext l; simp [GridD.bd, One.b15, g, Grid{grid}.g, gridW] <;> ring
theorem file {{Q : Tab}} {{XS YS : List Side}} {{J C : List (ℕ × ℕ)}} {{S : List ℕ}} {{co : Bool}} (h : fileB Q Z E o 1048576 XS YS J C S co = true) :
    (∀ c ∈ C, Cell 12 One.b15 One.q15 Q c.1 c.2) ∧ (∀ c ∈ S, Strip 12 One.b15 One.q15 Q c) ∧ (co = true → Part 12 One.b15 One.q15 Q 0 0 0 0 true true) :=
  @file_set g Grid{grid}.vol gL gd V rfl Grid{grid}.Bs Grid{grid}.good der L rfl B rfl ks rfl (Bool.and_eq_true_iff.1 zB_ok).2 Z (Bool.and_eq_true_iff.1 zB_ok).1 E e1 e2 e3 e4 e5 e6 eB eB' o Q XS YS J C S co h
end SigmaFifteen.Sto.Set{name}
#print axioms SigmaFifteen.Sto.Set{name}.file
''')
def h0(r): return max(2e-4,.0216*r) if r<.3 else min(.0054*r,.016)          # as in box/tab/grid.py
TANG=[]                           # (t, below, above): a disc at the distance t touches: cells next to t have at most the width `below` (r < t) or `above` (r > t), further away at most twice their distance from t; set by rule.py, used for h = '...t'
STRIP={'1':(0,256),'5':(0,16,40,80,144,256),'a':(0,6,12,19,26,34,42,50,59,68,78,88,98,109,120,131,143,155,168,181,195,210,225,240,256),
    'e':(0,3,6,9,12,15,18,21,24,27,31,35,39,43,47,51,55,59,63,67,71,75,79,83,87,92,97,102,107,112,117,122,127,132,137,142,147,152,157,162,168,174,180,186,192,198,204,210,216,222,228,234,240,246,252,256),
    'f':(0,4,8,12,16,20,24,28,32,36,41,46,51,56,61,66,71,76,81,86,91,96,102,108,114,120,126,132,138,144,150,156,162,168,175,182,189,196,203,210,217,224,231,238,245,252,256),
    'b':(0,3,6,9,12,15,19,22,26,30,34,38,42,46,50,54,59,63,68,73,78,83,88,93,98,103,109,114,120,125,131,137,143,149,155,161,168,174,181,188,195,202,210,217,225,232,240,248,256),
    'c':(0,2,4,6,8,10,12,14,16,18,20,22,24,27,30,33,36,39,42,45,48,51,54,57,60,63,66,69,72,75,79,83,87,91,95,99,103,107,111,115,119,123,127,131,135,139,143,148,153,158,163,168,173,178,183,188,193,198,203,208,213,218,223,228,234,240,246,252,256),
    'd':(0,2,4,6,9,12,15,18,21,24,27,30,33,36,39,43,47,51,55,59,63,67,71,75,79,83,88,93,98,103,108,113,118,123,128,133,138,144,150,156,162,168,174,180,186,192,198,204,211,218,225,232,239,246,253,256)}          # ends of the cells of a strip [s1, .001] (width h = '..~1', '..~5', '..~a'): one cell, five, about .0016 sqrt(distance)
def ends(w,h,lo=None):            # ends of the cells of a side [lo, lo + w], in 1/256 of it: h = largest width of a cell (equal cells), or a text '0.25': that times h0(lo), '0.25t': the same with the cells near TANG halved, or the list of the ends itself (graded cells of the strips near 0)
    if isinstance(h,(list,tuple)): assert h[0]==0 and h[-1]==256 and all(a<b for a,b in zip(h,h[1:])); return list(h)
    if isinstance(h,str) and '~' in h:          # '0.5~1': side of width '0.5' or, without lo, a strip; 'a0': width 2.5e-5 below .0039, 5e-5 above
        h,z=h.split('~')
        if lo is None: return list(STRIP[z])
    if h=='a0': h=2.5e-5 if lo<.0039 else 5e-5
    t=isinstance(h,str) and h[-1]=='t'
    if isinstance(h,str): h=float(h.rstrip('t'))*h0(lo)
    n=max(1,int(np.ceil(w/h-1e-6)))
    while True:                    # the rounded ends too: no cell more than 3 % wider than h; no cell above .02, otherwise its string can be refused
        assert n<=256,(w,h); L=[(256*i+n//2)//n for i in range(n+1)]
        if max(b-a for a,b in zip(L,L[1:]))*w<=256*max(h*(1+1e-6),min(1.03*h,.02)): break
        n+=1
    if not t: return L
    near=[z for z in TANG if lo-w<z[0]<lo+2*w]
    def ok(a,b):
        u,v=lo+w*a/256,lo+w*b/256; e=1e-9+w/1024
        return all(v-u<=(max(up,2*(u-t)) if u>=t-e else max(dn,2*(t-v)) if v<=t+e else min(up,dn))*1.02 for t,dn,up in near)
    def cut(a,b): return [b] if b-a<2 or ok(a,b) else cut(a,(a+b)//2)+cut((a+b)//2,b)
    R=[0]
    for a,b in zip(L,L[1:]): R+=cut(a,b)
    return R
S1=1.5e-4                         # where the computation of a strip (0, Y0] begins (StoG `Side.b`, theorem StoY2 `strip_snd2`): the distances below cost 1505 s1 in T (.23 at 1.5e-4); at most 4.99e-4
def zends(al,Y0=.001,s1=None):    # cells of a strip, which divide [s1, Y0] (use the same s1 in `pairs`): width about al sqrt(distance), at least 1/256
    s1=s1 or S1; h=(Y0-s1)/256; L=[0]
    while L[-1]<256: L.append(min(256,L[-1]+max(1,int(al*np.sqrt(s1+L[-1]*h)/h))))
    return L
def pairs(D,name,st,cells,h,extra=0.,hy=None,need=False,s1=None):          # s1: begin of the strips (default S1). need: also Need<name>.lean, a program that writes the raises Lean needs (StoG `needs`) to D/need/<name>.i32, one row of 1024 for every entry of D/need/<name>.json (c, c', a, b)
    m=json.load(open(D+'/meta.json')); Y=np.array(m['Y'])/2**28; ix=np.fromfile(D+'/ix.bin',np.uint32); sp=lambda c,e:int(ix[c*(c+1)//2+e]&255); XS={}; YS={}; J=[]; b1=round((s1 or S1)*2**28)
    def side(T,c,a,s,h):                                       # c = -1: the strip below the first node
        if (c,a,s) not in T:
            T[c,a,s]=(len(T),ends((Y[c+1]-Y[c])/s if c>=0 else Y[0]-(s1 or S1),h,Y[c]+a*(Y[c+1]-Y[c])/s if c>=0 else None))
        return T[c,a,s][0]
    K_=[]
    for c,e in cells:
        s=sp(max(c,0),max(e,0))
        for a in range(s if c>=0 else 1):
            for b in range(1 if e<0 else a+1 if c==e else s): J.append((side(XS,c,a,s if c>=0 else 1,h),side(YS,e,b,s if e>=0 else 1,hy or h))); K_.append((int(max(c,0)),int(max(e,0)),a,b))
    L=lambda T:'['+', '.join('⟨%d, %d, %d, %s, %d, %s⟩'%(max(k[0],0),*k[1:],*(('false',0) if k[0]>=0 else ('true',b1)),v[1]) for k,v in T.items())+']'
    lab='/-! REHEARSAL: the table is raised by %g everywhere; the theorem is about this raised table, not about the one of the certificate -/\n'%extra if extra else ''
    q='{ raw with oT := %d }'%(m['oT']-round(extra*32768)) if extra else 'raw'
    cor='theorem corner : Part 12 One.b15 One.q15 R.tab 0 0 0 0 true true := (Set%s.file ok).2.2 rfl\n'%st if (-1,-1) in [tuple(c) for c in cells] else ''
    open(D+'/src/Pair%s.lean'%name,'w').write(f'''import Store
import Set{st}
{HEAD}{lab}namespace SigmaFifteen.Sto.Pair{name}
open Data
def R : Raw := {q}
def XS : List Side := {L(XS)}
def YS : List Side := {L(YS)}
def J : List (ℕ × ℕ) := {J}
def C : List (ℕ × ℕ) := {[tuple(map(int,c)) for c in cells if c[1]>=0]}
def S : List ℕ := {[int(c[0]) for c in cells if c[1]<0<=c[0]]}
theorem ok : fileB R.tab Set{st}.Z Set{st}.E Set{st}.o 1048576 XS YS J C S {'true' if (-1,-1) in [tuple(c) for c in cells] else 'false'} = true := by native_decide
theorem cells : ∀ c ∈ C, Cell 12 One.b15 One.q15 R.tab c.1 c.2 := (Set{st}.file ok).1
theorem strips : ∀ c ∈ S, Strip 12 One.b15 One.q15 R.tab c := (Set{st}.file ok).2.1
{cor}end SigmaFifteen.Sto.Pair{name}
#print axioms SigmaFifteen.Sto.Pair{name}.cells
''')
    if need:
        import os; os.makedirs(D+'/need',exist_ok=True); json.dump(K_,open(D+'/need/%s.json'%name,'w'))
        open(D+'/src/Need%s.lean'%name,'w').write(f'''import Store
import Set{st}
{HEAD}namespace SigmaFifteen.Sto.Need{name}
open Data
def XS : List Side := {L(XS)}
def YS : List Side := {L(YS)}
def J : List (ℕ × ℕ) := {J}
#eval writeNeeds "{D}/need/{name}.i32" (needs raw.tab Set{st}.Z Set{st}.E Set{st}.o 1048576 XS YS J)
end SigmaFifteen.Sto.Need{name}
''')
    return sum((len(XS[k][1])-1) for k in XS),sum((len(YS[k][1])-1) for k in YS),len(J)
