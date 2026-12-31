"""mkgrid.py FILE.bin NU NS NAME DIR : module DIR/src/GridNAME.lean from the bins of native/gen/genbins.py: g, Bs, good (every bin is right), vol"""
import sys,os
F,nu,ns,N,D=sys.argv[1:6]; s=os.path.getsize(F); F=os.path.abspath(F)
open(f'{D}/src/Grid{N}.lean','w').write(f'''import Solutions.Sigma15.FiDec
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option autoImplicit false
namespace SigmaFifteen.Num.Grid{N}
/-- pieces of 4096 bytes: a longer number takes the compiler to C quadratic time -/
def raw : Array ℕ := nat_files% "{F}" 0 4096 {-(-s//4096)}
@[noinline] def Bs : List BinC := binsN (raw.foldr (fun x a => a <<< 32768 + x) 0) {s}
@[noinline] def g : GridD := gridW {nu} {ns} Bs
theorem ok : chkG g Bs = true := by native_decide
theorem good : ∀ b ∈ Bs, b.Good g := (chkG_ok ok).1
theorem vol : g.VolOK := (chkG_ok ok).2
end SigmaFifteen.Num.Grid{N}
#print axioms SigmaFifteen.Num.Grid{N}.vol
#eval ((SigmaFifteen.Num.Grid{N}.Bs.map fun b => b.P.length).sum, SigmaFifteen.Num.Grid{N}.Bs.length)
''')
