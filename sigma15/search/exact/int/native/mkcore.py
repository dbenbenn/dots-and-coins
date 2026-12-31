"""mkcore.py OUTDIR : one Mathlib-free file with the definitions of the integer checker, the data of the example files Fa (strings of a far cell), Nc (near cell, N and D) and FP, NP (pairs), and a program that times them as machine code"""
import re,sys
out=sys.argv[1]; S='/home/claude/claude/prove2me_workspace/Solutions/Sigma15/'
rd=lambda f: open(S+f+'.lean').read()
def blocks(t):
    """top-level commands"""
    b=[]; 
    for l in t.split('\n'):
        if re.match(r'(theorem|lemma|def|abbrev|structure|instance|noncomputable|private|/-|end|namespace|open|import|set_option|scoped|deriving|@\[|variable|section|local)',l) or not b: b.append(l)
        else: b[-1]+='\n'+l
    return b
def defs(f,only=None):
    r=[]
    for x in blocks(rd(f)):
        m=re.match(r'(def|abbrev|structure|scoped)\s*(\S*)',x)
        if not m: continue
        if re.search(r'Finset|∑|ℝ|\bSet |: Prop\b|MeasureTheory',x): continue
        if only and m.group(2) not in only: continue
        r.append(x)
    return '\n'.join(r)
hd='set_option maxRecDepth 1000000\nset_option exponentiation.threshold 200000\nset_option autoImplicit false\nnamespace SigmaFifteen.Num\n'
c='notation "ℕ" => Nat\nnotation "ℤ" => Int\n'+hd
for f in ['Num','NumS','NumP','NumU','NumX','NumRevS','NumFinS','NumSharpS']: c+=defs(f)+'\n'
c+=defs('NumEdgeS',{'EdgeH'})+'\n'+defs('NumColS',{'Pc'})+'\n'+defs('NumColGS',{'BinC','cellCN','cellCD'})+'\n'+defs('NumGridS',{'nth','prodsG','tabBd','pairG','Key','PairE'})+'\n'+defs('NumTabV',{'tabV'})+'\nend SigmaFifteen.Num\n'
open(out+'/Core.lean','w').write(c)
def data(f): # the definitions of an example file, in a namespace of its own
    t=rd('Ex/'+f); return '\n'.join(l for l in t.split('\n') if l.startswith('def ') and not re.match(r'def (g|Vs|vol|Kt|Kn|ks|kx|ky)\b',l) and 'GridD' not in l[:80])
def file(name,ns,imports):
    s=''.join(f'import {i}\n' for i in imports)+hd
    for n in ns: s+=f'namespace {n}\n{data(n)}\nend {n}\n'
    open(f'{out}/{name}.lean','w').write(s+'end SigmaFifteen.Num\n')
def strs(f):
    """the checks of a cell file, as functions of the number of tiles"""
    r=[]
    for m in re.finditer(r'^theorem (s\w+) : (cell\w+) tabV n C AN (.*?) = true := by decide \+kernel',rd('Ex/'+f),re.M):
        a=re.sub(r'(?<![\w.])([hNDm]m?\d+_\d+)',rf'{f}.\1',m.group(3)); r.append(f'{m.group(2)} tabV n {f}.C {f}.AN {a}')
    return r
bins={f:re.search(r'^import Solutions.Sigma15.Ex.(H\w+)',rd('Ex/'+f),re.M).group(1) for f in ('Fa','Nc')}
def pr(f):
    m=re.search(r'theorem all : \((pairG .*?)\) = true',rd('Ex/'+f),re.S).group(1); return m
pairs={f:pr(f) for f in ('FP','NP')}
need=[]
for f,p in pairs.items():
    for w in re.findall(r'(\w+)\.(?:S|Cq|o)\b',p):
        if w not in need+['Fa','Nc']: need.append(w)
sets=[x for x in need if x.endswith('S')]; cells=[x for x in need if not x.endswith('S')]
file('DataF',[bins['Fa'],'Fa'],['Core']); file('DataN',[bins['Nc'],'Nc'],['Core']); file('DataP',sets+cells+['FP','NP'],['Core'])
m='import DataF\nimport DataN\nimport DataP\n'+hd
for f in ('Fa','Nc'): m+=f'def L{f} : List (ℕ → Bool) := [\n'+',\n'.join('  fun n => '+x for x in strs(f))+']\n'
for f,p in pairs.items(): m+=f'def P{f} (d : ℕ) : Bool := '+re.sub(r'^pairG F',f'pairG (mkFmtS (512 + d) 64)',re.sub(r'\bt_(\w+)',rf'{f}.t_\1',p))+'\n'
m+='''end SigmaFifteen.Num
open SigmaFifteen.Num
def run (s : String) (L : List (Nat → Bool)) (n : Nat) (rep : Nat) : IO Unit := do
  let t ← IO.monoNanosNow
  let mut ok := 0
  let mut bad := 0
  for _ in [0:rep] do
    for f in L do
      if f n then ok := ok + 1 else bad := bad + 1
  let u ← IO.monoNanosNow
  IO.println s!"{s}: accepted {ok}, refused {bad}, {(u - t) / 1000 / rep} microseconds per round"
def main (a : List String) : IO Unit := do
  let z := (a.head!).toNat!
  run "strings of the far cell Fa" LFa (512 + z) 3
  run "strings of the near cell Nc" LNc (512 + z) 1
  run "far pair FP" [PFP] z 20
  run "near pair NP" [PNP] z 20
'''
open(out+'/Main.lean','w').write(m); print(bins,sets,cells,len(strs('Fa')),len(strs('Nc')))
