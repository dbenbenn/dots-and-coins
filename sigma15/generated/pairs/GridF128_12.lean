import Solutions.Sigma15.FiDec
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option autoImplicit false
namespace SigmaFifteen.Num.GridF128_12
/-- pieces of 4096 bytes: a longer number takes the compiler to C quadratic time -/
def raw : Array ℕ := nat_files% "/tmp/sigma15-native/bins/N128_12.bin" 0 4096 1395
@[noinline] def Bs : List BinC := binsN (raw.foldr (fun x a => a <<< 32768 + x) 0) 5713656
@[noinline] def g : GridD := gridW 128 12 Bs
theorem ok : chkG g Bs = true := by native_decide
theorem good : ∀ b ∈ Bs, b.Good g := (chkG_ok ok).1
theorem vol : g.VolOK := (chkG_ok ok).2
end SigmaFifteen.Num.GridF128_12
#print axioms SigmaFifteen.Num.GridF128_12.vol
#eval ((SigmaFifteen.Num.GridF128_12.Bs.map fun b => b.P.length).sum, SigmaFifteen.Num.GridF128_12.Bs.length)
