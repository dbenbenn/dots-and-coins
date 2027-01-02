import Solutions.Sigma15R.PrYs
import Solutions.Sigma15R.PrV3
/-! # Pairs, program 4: soundness of `chkY4`

`chkY4_sound` is `chkV_sound` with `chkY4 … = true` as the hypothesis: `chkY4` is `P3.chkV` with the heuristic `spY4`, and `P3.chkV_sound` holds for every
heuristic. The conclusion is literally that of `chkV_sound`. -/
set_option autoImplicit false
namespace SigmaFifteen.FarR.Pair
open MeasureTheory TM SigmaFourteen SigmaFourteen.Rotlat SigmaFifteen
open SigmaFifteen.FarR.OneB (I64)
open SigmaFifteen.FarR.OneB.I64
namespace Z

/-- **the recursion of program 4 is sound** -/
theorem chkY4_sound (hC : OneB.Sm.CosOK) {bp0 bp1 : Pp.BP} {F0 F1 : PQ → ℝ → ℝ} (h0 : PSpec bp0 F0) (h1 : PSpec bp1 F1)
    {z0 z1 : ℤ} (hz0p : 0 ≤ z0) (hz : z0 < z1) {single : Bool} {tol : Float} {n d : ℕ} {b : Bv}
    (hb : chkY4 Pgen rules_gen p0_gen bp0 bp1 z0 z1 single tol n d b = true) {x : PQ} {ψ z : ℝ} (hin : InBv b x ψ z)
    (hz0 : (z0 : ℝ) / 2 ^ 28 ≤ z) (hz1 : z ≤ (z1 : ℝ) / 2 ^ 28) (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ Real.pi / 6)
    (hx : ¬ isLat x) (hw : ¬ isLat (circ z ψ)) (hy : single = false → ¬ isLat (x - circ z ψ)) :
    Gs single x (circ z ψ) ≤ Bes.lin (z0 / 2 ^ 28) (z1 / 2 ^ 28) (F0 x ψ) (F1 x ψ) z :=
  P3.chkV_sound hC h0 h1 hz0p hz hb hin hz0 hz1 hψ0 hψ1 hx hw hy

end Z
end SigmaFifteen.FarR.Pair
#print axioms SigmaFifteen.FarR.Pair.Z.chkY4_sound
