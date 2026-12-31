import Solutions.Sigma15.FiDec
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option autoImplicit false
namespace SigmaFifteen.Num.GridF32_1
/-- pieces of 4096 bytes: a longer number takes the compiler to C quadratic time -/
def raw : Array ℕ := nat_files% "/tmp/sigma15-native/bins/N32_1.bin" 0 4096 80
@[noinline] def Bs : List BinC := binsN (raw.foldr (fun x a => a <<< 32768 + x) 0) 323920
@[noinline] def g : GridD := gridW 32 1 Bs
theorem ok : chkG g Bs = true := by native_decide
theorem good : ∀ b ∈ Bs, b.Good g := (chkG_ok ok).1
theorem vol : g.VolOK := (chkG_ok ok).2
end SigmaFifteen.Num.GridF32_1
#print axioms SigmaFifteen.Num.GridF32_1.vol
#eval ((SigmaFifteen.Num.GridF32_1.Bs.map fun b => b.P.length).sum, SigmaFifteen.Num.GridF32_1.Bs.length)
