"""mkfi.py [FINE] : Fi*.lean from Num*.lean (see FiS.lean): the geometry of the pieces of a bin with FINE times the directions of the table. Default 64; for 256 the unit STEP must be finer (its error times 32768 steps is too large)."""
import re,sys
FI=int((sys.argv[1:] or ['64'])[0]); Q=256*FI; N=3072*FI
from decimal import Decimal as D,getcontext
getcontext().prec=60
pi=D('3.14159265358979323846264338327950288419716939937510582097494')
SX=2*pi*2**40/N; ST=int(SX.to_integral_value()); BND=Q*10//4096          # step_near1: error at most 1/BND
assert abs(SX-ST)*BND<1
W='/home/claude/claude/prove2me_workspace/Solutions/Sigma15/'
rd=lambda m:open(W+m+'.lean').read()
def wr(m,t):
    for k,v in dict(FI=FI,N=N,ST=ST,Q1=Q+1,Q=Q,BND=BND).items(): t=t.replace('{%s}'%k,str(v))
    open(W+m+'.lean','w').write(t)
MAP={'NumTab':'FiTab','NumBinS':'FiBinS','NumColS':'FiColS','NumEdge4':'FiEdge4','NumEdge5':'FiEdge5','NumEdge6':'FiEdge6','NumEdge':'FiEdge','NumBin2':'FiBin2','NumBin':'FiBin','NumCol1':'FiCol1','NumCol':'FiCol'}
def sub(t):
    t=re.sub(r'\b3072\b','{N}',t); t=re.sub(r'2248839617','{ST}',t)
    t=re.sub(r"(≤ |Nat\.ble \(uc \+' uh\) |Nat\.ble a1 )256\b",r'\g<1>{Q}',t)
    return t
def imports(t,m):
    L=[]
    for x in re.findall(r'^import Solutions\.Sigma15\.(\S+)',t,re.M): L.append('import Solutions.Sigma15.'+x); L+= ['import Solutions.Sigma15.'+MAP[x]] if x in MAP else ['import Solutions.Sigma15.FiS'] if x in('NumEdgeS','NumSpec') else []
    return list(dict.fromkeys(L+['import Solutions.Sigma15.FiS']))
def defs(t,names):      # the definitions with these names, with their comments
    out=[]
    for n in names:
        i=re.search(r'^(noncomputable )?(def|structure|theorem) '+re.escape(n)+r'\b',t,re.M).start()
        j=t.rfind('\n\n' ,0,i); k=t.rfind('-/\n',0,i)
        s=i
        if k>=0 and t[k+3:i].strip()=='': s=t.rfind('/--',0,i)
        e=re.search(r'\n(?=/--|def |theorem |end |structure |noncomputable |/-!|variable|\n)',t[i:]); out.append(t[s:i+e.start()])
    return '\n'.join(out)
def drop(t,n): d=defs(t,[n]); assert d in t; return t.replace(d+'\n','')
AR='''
/-- `2^39 (tan u1 - tan u0 - (l / ld) (u1 - u0))` for the directions with the entries `e0`, `e1`, `2 uh` apart, from above and from below (`FiAr.ar_ok`) -/
def arU (e0 e1 uh l ld : ℕ) : ℕ := (fun Xl Xh => (fun Er => (fun A => uh *' (STEP +' 1) *' (A *' ld -' l *' 1152921504606846976) /' (ld *' 1152921504606846976) +' 1)
    ((1152921504606846976 -' Xl +' Er) *' 72057594037927936 /' ((e0 %' 1073741824 -' 268435457) *' (e1 %' 1073741824 -' 268435457)) +' 1)) (Xh *' uh *' (STEP +' 1) /' 1099511627776 +' 1))
  (2 *' uh *' uh *' (STEP -' 1) *' (STEP -' 1) /' 3145728) (2 *' uh *' uh *' (STEP +' 1) *' (STEP +' 1) /' 3145728 +' 1)
def arD (e0 e1 uh l ld : ℕ) : ℕ := (fun Xh => (fun Er => (fun A => uh *' (STEP -' 1) *' (A *' ld -' l *' 1152921504606846976) /' (ld *' 1152921504606846976))
    ((1152921504606846976 -' (Xh +' Er)) *' 72057594037927936 /' ((e0 %' 1073741824 -' 268435455) *' (e1 %' 1073741824 -' 268435455)))) (Xh *' uh *' (STEP +' 1) /' 1099511627776 +' 1))
  (2 *' uh *' uh *' (STEP +' 1) *' (STEP +' 1) /' 3145728 +' 1)
/-- the area -/
def arChk (e0 e1 uh la ld v0 v1 : ℕ) : Bool := Nat.ble 1 v0 && Nat.ble v0 (arD e0 e1 uh la ld) && Nat.ble (arU e0 e1 uh la ld) v1
'''
S=rd('NumSpec')
wr('FiS','''import Solutions.Sigma15.NumSpec
import Solutions.Sigma15.NumEdgeS
/-!
# Finer directions for the geometry of the bins (generated from Num*.lean by native/gen/mkfi.py)

`Fi*.lean` are the files `Num*.lean` about the pieces of a bin with {N} instead of 3072 directions; everything that does not depend on this number is shared with `Num`.
The table has only the directions from `0` to `π / 6`. The strings are computed with the old table: the files here end in facts about the boxes (`FiCol.colGeo_ok`), which do not mention a table.
-/
set_option autoImplicit false
namespace SigmaFifteen.NumF
open SigmaFifteen.Num
/-- number of directions of a full turn -/
def NA : ℕ := {N}
/-- ... that is, `FI` for one of the table of `Num` -/
def FI : ℕ := {FI}
/-- `2 π / NA` at scale `2 ^ 40` -/
def STEP : ℕ := {ST}
'''+sub(defs(rd('Num'),['entry']))+'''
/-- the entries from `0` to `π / 6` are near cosine and sine -/
def TabOK (tab : ℕ) : Prop := ∀ a < {Q1}, entry tab a % 1073741824 ≤ 536870912 ∧ entry tab a / 1073741824 ≤ 536870912 ∧
  |((entry tab a % 1073741824 : ℕ) : ℝ) - 2 ^ 28 - 2 ^ 28 * Real.cos (2 * Real.pi * a / NA)| ≤ 1 ∧
  |((entry tab a / 1073741824 : ℕ) : ℝ) - 2 ^ 28 - 2 ^ 28 * Real.sin (2 * Real.pi * a / NA)| ≤ 1
'''+sub(defs(rd('NumEdgeS'),['atE','endE','tanChk'])+AR+defs(rd('NumEdgeS'),['edgeC','edgeChk','unitChk']))+'\nend SigmaFifteen.NumF\n')
for m,n in MAP.items():
    t=rd(m)
    if m=='NumColS': t=drop(t,'LawOK')
    I=imports(t,m)+(['import Solutions.Sigma15.FiAr'] if m=='NumEdge6' else []); t=re.sub(r'^import .*\n','',t,flags=re.M); t=sub(t)
    t=t.replace('namespace SigmaFifteen.Num\n','namespace SigmaFifteen.NumF\nopen SigmaFifteen.Num\n').replace('end SigmaFifteen.Num\n','end SigmaFifteen.NumF\n').replace('/-!\n#','/-! (generated by native/gen/mkfi.py)\n#',1)
    if m=='NumTab':
        k=defs(t,['step_near']); t=t.replace(k,k+'\n'+k.replace('theorem step_near','theorem step_near1').replace('≤ 1 :=','≤ 1 / {BND} :='))
    if m=='NumEdge6':
        k=defs(t,['arChk_ok']); t=t.replace('import Solutions.Sigma15.NumEdge5\n','import Solutions.Sigma15.NumEdge5\nimport Solutions.Sigma15.FiAr\n').replace(k,'''/-- **The area** -/
theorem arChk_ok {e0 e1 uh la ld v0 v1 : ℕ} {u0 u1 : ℝ} (h : arChk e0 e1 uh la ld v0 v1 = true) (hd : 0 < ld) (hu : u1 - u0 = 2 * (2 * Real.pi * uh / NA)) (h0 : 0 ≤ u0) (h1 : u1 ≤ Real.pi / 6)
    (hc0 : |((e0 % 1073741824 : ℕ) : ℝ) - 2 ^ 28 - 2 ^ 28 * Real.cos u0| ≤ 1) (hc1 : |((e1 % 1073741824 : ℕ) : ℝ) - 2 ^ 28 - 2 ^ 28 * Real.cos u1| ≤ 1) :
    (v0 : ℝ) ≤ 2 ^ 39 * (FF (la / ld) u1 - FF (la / ld) u0) ∧ 2 ^ 39 * (FF (la / ld) u1 - FF (la / ld) u0) ≤ v1 := by
  simp only [arChk, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨a, b⟩, c⟩ := h
  obtain ⟨k0, k1⟩ := ar_ok (l := la) hd hu h0 h1 hc0 hc1
  have e : FF (la / ld) u1 - FF (la / ld) u0 = Real.tan u1 - Real.tan u0 - la / ld * (u1 - u0) := by unfold FF; ring
  rw [e]
  exact ⟨le_trans (by exact_mod_cast b) (k0 (by omega)), k1.trans (by exact_mod_cast c)⟩
''')
    if m=='NumEdge': t=t.replace('(by rw [← e0, ← e1]; ring) a3 a4 (Real.sin_nonneg_of_nonneg_of_le_pi g0 (by linarith)) b3 b4\n    (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))','(by rw [← e0, ← e1]; ring) g0 (by linarith) a3 b3')
    if m=='NumColS': t=t.replace("(tnD (entry tab q) -' (tnU (entry tab p) +' uh *' (STEP +' 1) *' l /' ld +' 1))","(arD (entry tab p) (entry tab q) uh l ld)").replace("(tnU (entry tab q) -' (tnD (entry tab p) +' uh *' (STEP -' 1) *' l /' ld))","(arU (entry tab p) (entry tab q) uh l ld)")
    if m=='NumCol1':
        i=t.index('    obtain ⟨t1, t2⟩ := tan_tab'); j=t.index('/-- a point near the center'); t=t[:i]+'''    have a : bin_ang q - bin_ang p = 2 * (2 * Real.pi * uh / NA) := by rw [ang_diff hpq, show q - p = 2 * uh by omega]; push_cast; ring
    obtain ⟨k0, k1⟩ := ar_ok (l := l) (uh := uh) hd a (ang_nn p) (ang_le h1) (ht p ((hpq.trans h1).trans_lt (by norm_num [NA]))).2.2.1 (ht q (h1.trans_lt (by norm_num [NA]))).2.2.1
    have e' : 2 ^ 39 * Real.tan (bin_ang q) - 2 ^ 39 * Real.tan (bin_ang p) - uh * (2 ^ 40 * (2 * Real.pi / NA)) * l / ld = 2 ^ 39 * (Real.tan (bin_ang q) - Real.tan (bin_ang p) - l / ld * (bin_ang q - bin_ang p)) := by
      rw [a]; ring
    refine ⟨?_, by rw [e, e']; exact k1⟩
    rcases Nat.eq_zero_or_pos (arD (entry tab p) (entry tab q) uh l ld) with z | z
    · rw [z, Nat.cast_zero]; exact v0
    · rw [e, e']; exact k0 z

'''+t[j:]
    if m in('NumTab','NumEdge'): t=t.replace('abs_le.1 step_near','abs_le.1 step_near1')
    if m=='NumCol': t=t.replace('end SigmaFifteen.NumF\n',sub(defs(rd('NumZCC'),['pc_bin']))+'\nend SigmaFifteen.NumF\n')
    wr(n,'\n'.join(I)+'\n'+t)
# table
def cs(x):
    c=s=D(0); a=D(1); k=0
    while abs(a)>D(10)**-55:
        if k%2==0: c+=a*(1 if k%4==0 else -1)
        else: s+=a*(1 if k%4==1 else -1)
        k+=1; a*=x/k
    return c,s
st=2*pi/N; c,s=cs(st); C=int(c*2**64); Sn=int(s*2**64); v=round(st*2**80); tab=0
for a in range(Q+1):
    x,y=cs(st*a); tab|=(int((x*2**28+2**28).to_integral_value())|(int((y*2**28+2**28).to_integral_value())<<30))<<(60*a)
t=rd('NumTabV'); i=t.index('/-- the table -/'); t=t[:i]
import sys; sys.set_int_max_str_digits(0)
O=2**64; old=dict(c=18446705489741489203,s=37729241705452134)
t=t.replace(str(old['c']),str(C)).replace(str(old['s']),str(Sn)).replace(str(old['c']+old['s']-O),str(C+Sn-O)).replace('2472625308356991263534',str(v))
t=t.replace('3072 entries','{Q1} entries').replace('`(1, 0)` 3072','`(1, 0)` {Q1}')
t=t.replace('tabGo 3072','tabGo {Q1}').replace('j + k ≤ 3072','j + k ≤ {Q1}').replace('(j : ℝ) ≤ 3072','(j : ℝ) ≤ {Q1}').replace('j ≤ 3072','j ≤ {Q1}').replace("a < 3072 := ha","a < {Q1} := ha").replace('tabGo_ok tab 3072','tabGo_ok tab {Q1}')
t=re.sub(r'\b3072\b','{N}',t).replace('Nat.mod_eq_of_lt ha]','Nat.mod_eq_of_lt (ha.trans (by norm_num [NA]))]')
t=t.replace('import Solutions.Sigma15.NumSpec\n','import Solutions.Sigma15.FiS\n').replace('namespace SigmaFifteen.Num\n','namespace SigmaFifteen.NumF\nopen SigmaFifteen.Num\n').replace('/-!\n#','/-! (generated by native/gen/mkfi.py)\n#',1)
t+='/-- the table -/\ndef tabV : ℕ := '+hex(tab)+'\ntheorem tabV_chk : tabChk tabV = true := by decide +kernel\n/-- **The table is correct.** -/\ntheorem tabV_ok : TabOK tabV := tabChk_ok tabV_chk\nend SigmaFifteen.NumF\n'
wr('FiTabV',t)
