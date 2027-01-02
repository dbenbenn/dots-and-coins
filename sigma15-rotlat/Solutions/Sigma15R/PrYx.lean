import Solutions.Sigma15R.PrYw
import Solutions.Sigma15R.PrYv
/-! # Pairs, program 6: soundness of `chkY6` and `chkY6x` (statements of `chkV_sound`; `P5.chkV_sound` holds for every heuristic) -/
set_option autoImplicit false
namespace SigmaFifteen.FarR.Pair
open MeasureTheory TM SigmaFourteen SigmaFourteen.Rotlat SigmaFifteen
open SigmaFifteen.FarR.OneB (I64)
open SigmaFifteen.FarR.OneB.I64
namespace Z
/-- **program 6 (heuristic of program 3) is sound** -/
theorem chkY6_sound (hC : OneB.Sm.CosOK) {bp0 bp1 : Pp.BP} {F0 F1 : PQ → ℝ → ℝ} (h0 : PSpec bp0 F0) (h1 : PSpec bp1 F1)
    {z0 z1 : ℤ} (hz0p : 0 ≤ z0) (hz : z0 < z1) {single : Bool} {tol : Float} {n d : ℕ} {b : Bv}
    (hb : chkY6 Pgen rules_gen p0_gen bp0 bp1 z0 z1 single tol n d b = true) {x : PQ} {ψ z : ℝ} (hin : InBv b x ψ z)
    (hz0 : (z0 : ℝ) / 2 ^ 28 ≤ z) (hz1 : z ≤ (z1 : ℝ) / 2 ^ 28) (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ Real.pi / 6)
    (hx : ¬ isLat x) (hw : ¬ isLat (circ z ψ)) (hy : single = false → ¬ isLat (x - circ z ψ)) :
    Gs single x (circ z ψ) ≤ Bes.lin (z0 / 2 ^ 28) (z1 / 2 ^ 28) (F0 x ψ) (F1 x ψ) z :=
  P5.chkV_sound hC h0 h1 hz0p hz hb hin hz0 hz1 hψ0 hψ1 hx hw hy

/-- **program 6 (heuristic of program 4) is sound** -/
theorem chkY6x_sound (hC : OneB.Sm.CosOK) {bp0 bp1 : Pp.BP} {F0 F1 : PQ → ℝ → ℝ} (h0 : PSpec bp0 F0) (h1 : PSpec bp1 F1)
    {z0 z1 : ℤ} (hz0p : 0 ≤ z0) (hz : z0 < z1) {single : Bool} {tol : Float} {n d : ℕ} {b : Bv}
    (hb : chkY6x Pgen rules_gen p0_gen bp0 bp1 z0 z1 single tol n d b = true) {x : PQ} {ψ z : ℝ} (hin : InBv b x ψ z)
    (hz0 : (z0 : ℝ) / 2 ^ 28 ≤ z) (hz1 : z ≤ (z1 : ℝ) / 2 ^ 28) (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ Real.pi / 6)
    (hx : ¬ isLat x) (hw : ¬ isLat (circ z ψ)) (hy : single = false → ¬ isLat (x - circ z ψ)) :
    Gs single x (circ z ψ) ≤ Bes.lin (z0 / 2 ^ 28) (z1 / 2 ^ 28) (F0 x ψ) (F1 x ψ) z :=
  P5.chkV_sound hC h0 h1 hz0p hz hb hin hz0 hz1 hψ0 hψ1 hx hw hy

end Z
end SigmaFifteen.FarR.Pair
#print axioms SigmaFifteen.FarR.Pair.Z.chkY6_sound
#print axioms SigmaFifteen.FarR.Pair.Z.chkY6x_sound
