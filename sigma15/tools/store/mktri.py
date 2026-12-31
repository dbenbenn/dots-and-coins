"""mktri.py DIR NFILES [K0] : files of the triangle check for the store and the certificate in DIR (native_decide), balanced by the times in DIR/diag.txt (diag.py); cells i with a failing triple there are left out and listed.
Writes DIR/src/{Fine,Tri*,Final}.lean and DIR/tri.json. Final: 15 <= sigma from the files, everything that is missing is a hypothesis of the theorem.
Without failing cells also Fifteen.lean: 15 <= sigma without hypotheses, from Final, SAll (mks.py) and PairAll (onepass.py all)."""
import sys,re,json,os
D,NF=sys.argv[1],int(sys.argv[2]); k0=int(sys.argv[3]) if len(sys.argv)>3 else 10; T={}; bad=[]
for l in open(D+'/diag.txt'):
    if l.startswith('i '):
        i=int(l.split()[1]); a=list(map(int,re.search(r'\[(.*)\]',l).group(1).split(','))); T[i]=a[1]*.03+a[2]*2+a[4]*.05+1
        if a[3]+a[5]: bad.append(i)
H='set_option maxHeartbeats 0\nset_option autoImplicit false\n'; NS='namespace SigmaFifteen.Sto.Cert\nopen Data\n'
rs=[]          # maximal ranges without a failing i, cut to at most the share of a file
tot=sum(t for i,t in T.items() if i not in bad); sh=tot/NF; cur=None
for i in sorted(T):
    if i in bad: cur=None; continue
    if cur is None or cur[2]+T[i]>sh: cur=[i,i+1,0.]; rs.append(cur)
    cur[1]=i+1; cur[2]+=T[i]
F=[[0.,[]] for _ in range(NF)]
for r in sorted(rs,key=lambda r:-r[2]): f=min(F); f[0]+=r[2]; f[1].append((r[0],r[1]))
open(D+'/src/Fine.lean','w').write('import StoreCert\nimport Solutions.Sigma15.StoF\n'+H+NS+'theorem fine : fineB raw.tab cert runs1 (-692187) = true := by native_decide\nend SigmaFifteen.Sto.Cert\n')
for n,(_,l) in enumerate(F):
    l.sort(); L='[%s]'%', '.join('(%d, %d)'%r for r in l)
    open(D+'/src/Tri%d.lean'%n,'w').write('import StoreCert\nimport Solutions.Sigma15.StoF\n'+H+NS+f'''/-- cells of the largest side -/
def l{n} : List (ℕ × ℕ) := {L}
def chk{n} : Bool := let D := dat raw.tab cert; l{n}.all fun r => D.run {k0} r.1 r.2 && D.runT {k0} r.1 r.2
theorem c{n} : chk{n} = true := by native_decide
theorem t{n} : ∀ r ∈ l{n}, (dat raw.tab cert).run {k0} r.1 r.2 = true ∧ (dat raw.tab cert).runT {k0} r.1 r.2 = true := fun r hr => by
  have := List.all_eq_true.1 c{n} r hr
  rwa [Bool.and_eq_true] at this
end SigmaFifteen.Sto.Cert
''')
B='[%s]'%', '.join('(%d, %d)'%(i,i+1) for i in bad); al=' ++ '.join('l%d'%n for n in range(NF))
hyp=f'\n    (missing : ∀ r ∈ m, (dat raw.tab cert).run {k0} r.1 r.2 = true ∧ (dat raw.tab cert).runT {k0} r.1 r.2 = true)' if bad else ''
prf='simp only [List.mem_append] at hr\n    '+'rcases hr with '+'('*NF+'hr'+' | hr)'*NF+'\n'+''.join('    · exact t%d r hr\n'%n for n in range(NF))+('    · exact missing r hr\n' if bad else '    · simp [m] at hr\n')
open(D+'/src/Final.lean','w').write('import Fine\n'+''.join('import Tri%d\n'%n for n in range(NF))+'import Solutions.Sigma15.Ex.K0\n'+H+NS+f'''/-- the cells of the largest side whose check fails or was not made -/
def m : List (ℕ × ℕ) := {B}
theorem cov : coverB ({al} ++ m) cert.X.size = true := by native_decide
/-- **sigma ≥ 15 from the files; what is not proved yet is a hypothesis** -/
theorem fifteen_if (one : ∀ r ∈ runs1, r.run.OK 12 One.b15 One.q15)
    (pair : ∀ c c', c' ≤ c → c + 1 < raw.Y.size → Cell 12 One.b15 One.q15 raw.tab c c')
    (strip : ∀ c, c + 1 < raw.Y.size → Strip 12 One.b15 One.q15 raw.tab c) (corner : Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true){hyp} : 15 ≤ BundoNakai.sigma := by
  have H : ∀ r ∈ {al} ++ m, (dat raw.tab cert).run {k0} r.1 r.2 = true ∧ (dat raw.tab cert).runT {k0} r.1 r.2 = true := fun r hr => by
    {prf}
  refine fifteen_of_store (R := raw) (I := cert) (l := runs1) rfl rfl fine ?_ ?_ One.q15_valid ?_ one pair strip corner cov cov (fun r hr => (H r hr).1) (fun r hr => (H r hr).2)
  · norm_num [One.b15]
  · intro a b h; unfold One.b15; gcongr
  · have := Num.const15; norm_num at this ⊢; exact this
end SigmaFifteen.Sto.Cert
#print axioms SigmaFifteen.Sto.Cert.fifteen_if
''')
if not bad: open(D+'/src/Fifteen.lean','w').write('import Final\nimport SAll\nimport PairAll\n'+H+"""/-- **sigma ≥ 15**: triangles (`Final`), one partner (`SAll`), pairs, strips and the corner (`PairAll`) -/
theorem SigmaFifteen.fifteen : 15 ≤ BundoNakai.sigma :=
  SigmaFifteen.Sto.Cert.fifteen_if SigmaFifteen.Sto.Data.one SigmaFifteen.Sto.pairs_all SigmaFifteen.Sto.strips_all SigmaFifteen.Sto.corner
#print axioms SigmaFifteen.fifteen
""")
json.dump(dict(files=[f[1] for f in F],bad=bad),open(D+'/tri.json','w')); print(NF,'files, ranges',[len(f[1]) for f in F],'; missing i:',len(bad))
