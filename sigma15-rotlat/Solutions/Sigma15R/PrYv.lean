import Solutions.Sigma15R.PrYu
import Solutions.Sigma15R.PrV3
/-! # Pairs, program 5: soundness of `chkY5` and `chkY5x`

The statements are those of `chkV_sound` with `chkY5 … = true`, `chkY5x … = true` as the hypothesis. -/
set_option autoImplicit false
namespace SigmaFifteen.FarR.Pair
open MeasureTheory TM SigmaFourteen SigmaFourteen.Rotlat SigmaFifteen
open SigmaFifteen.FarR.OneB (I64)
open SigmaFifteen.FarR.OneB.I64
namespace P5
/-- **the check of one box**: by cases, from the box theorems of program 3 and of programs 1 and 2 -/
theorem boxV_sound (hC : OneB.Sm.CosOK) {bp0 bp1 : Pp.BP} {F0 F1 : PQ → ℝ → ℝ} (h0 : PSpec bp0 F0) (h1 : PSpec bp1 F1) {z0 z1 : ℤ} (hz : z0 < z1) {single : Bool} {tol : Float} {both : Bool} {b : Bv}
    (hb : boxV Pgen rules_gen p0_gen bp0 bp1 z0 z1 single tol both b = true) {x : PQ} {ψ z : ℝ} (hin : InBs single b x ψ z)
    (hz0 : (z0 : ℝ) / 2 ^ 28 ≤ z) (hz1 : z ≤ (z1 : ℝ) / 2 ^ 28) (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ Real.pi / 6) :
    Gs single x (circ z ψ) ≤ Bes.lin (z0 / 2 ^ 28) (z1 / 2 ^ 28) (F0 x ψ) (F1 x ψ) z := by
  rcases Bool.or_eq_true_iff.1 hb with h | h
  · exact P3.boxV_sound hC h0 h1 hz h hin hz0 hz1 hψ0 hψ1
  · exact Pair.boxV_sound hC h0 h1 hz (Bool.and_eq_true_iff.1 h).2 hin hz0 hz1 hψ0 hψ1

/-- **the recursion over boxes with polar covers** -/
theorem chkV_sound (hC : OneB.Sm.CosOK) {bp0 bp1 : Pp.BP} {F0 F1 : PQ → ℝ → ℝ} (h0 : PSpec bp0 F0) (h1 : PSpec bp1 F1)
    {z0 z1 : ℤ} (hz0p : 0 ≤ z0) (hz : z0 < z1) {single : Bool} {tol : Float} {sp : Bv → ℕ} {tr : Bv → I64 BB × I64 BB} {n t5 d k : ℕ} {b : Bv}
    (hb : chkV Pgen rules_gen p0_gen bp0 bp1 z0 z1 single tol sp tr n t5 d k b = true) {x : PQ} {ψ z : ℝ} (hin : InBv b x ψ z)
    (hz0 : (z0 : ℝ) / 2 ^ 28 ≤ z) (hz1 : z ≤ (z1 : ℝ) / 2 ^ 28) (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ Real.pi / 6)
    (hx : ¬ isLat x) (hw : ¬ isLat (circ z ψ)) (hy : single = false → ¬ isLat (x - circ z ψ)) :
    Gs single x (circ z ψ) ≤ Bes.lin (z0 / 2 ^ 28) (z1 / 2 ^ 28) (F0 x ψ) (F1 x ψ) z := by
  have z0' : 0 < z := by
    have a : (0 : ℝ) ≤ z0 := by exact_mod_cast hz0p
    have b : 0 ≤ z := le_trans (by positivity) hz0
    refine lt_of_le_of_ne b fun e => hw ⟨0, 0, ?_⟩
    rw [← e]; ext <;> simp [circ, latPt]
  replace hin : InBs single b x ψ z := Or.inl hin
  induction d generalizing b k with
  | zero => unfold chkV at hb; exact boxV_sound hC h0 h1 hz hb hin hz0 hz1 hψ0 hψ1
  | succ d ih =>
    unfold chkV at hb
    rcases Bool.or_eq_true_iff.1 hb with h | h
    · exact boxV_sound hC h0 h1 hz h hin hz0 hz1 hψ0 hψ1
    dsimp only at h
    split at h
    · have h := Bool.and_eq_true_iff.1 h
      rcases halvesS_cov (sp b) hin with i | i
      · exact ih h.1 i
      · exact ih h.2 i
    · split at h
      · rename_i L eL
        have key : ∃ b' ∈ L, InBs single b' x ψ z := by
          rcases hin with hin | ⟨-, d1, d2, q, r1, r2, r3, r4, u, hk, -⟩
          · split at eL
            · obtain ⟨b', hm, hi⟩ := coverW_cov hC hz eL hin hw z0' hψ0 hψ1
              exact ⟨b', hm, Or.inl hi⟩
            · exact cover_cov hC hz eL hin hx hy
          · exfalso
            split at eL
            · unfold coverW at eL; rw [hk] at eL; cases eL
            · unfold cover at eL; rw [hk] at eL; cases eL
        obtain ⟨b', hm, hi⟩ := key
        exact ih (List.all_eq_true.1 h b' hm) hi
      · cases h
end P5
namespace Z
/-- **program 5 (heuristic of program 3) is sound** -/
theorem chkY5_sound (hC : OneB.Sm.CosOK) {bp0 bp1 : Pp.BP} {F0 F1 : PQ → ℝ → ℝ} (h0 : PSpec bp0 F0) (h1 : PSpec bp1 F1)
    {z0 z1 : ℤ} (hz0p : 0 ≤ z0) (hz : z0 < z1) {single : Bool} {tol : Float} {n d : ℕ} {b : Bv}
    (hb : chkY5 Pgen rules_gen p0_gen bp0 bp1 z0 z1 single tol n d b = true) {x : PQ} {ψ z : ℝ} (hin : InBv b x ψ z)
    (hz0 : (z0 : ℝ) / 2 ^ 28 ≤ z) (hz1 : z ≤ (z1 : ℝ) / 2 ^ 28) (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ Real.pi / 6)
    (hx : ¬ isLat x) (hw : ¬ isLat (circ z ψ)) (hy : single = false → ¬ isLat (x - circ z ψ)) :
    Gs single x (circ z ψ) ≤ Bes.lin (z0 / 2 ^ 28) (z1 / 2 ^ 28) (F0 x ψ) (F1 x ψ) z :=
  P5.chkV_sound hC h0 h1 hz0p hz hb hin hz0 hz1 hψ0 hψ1 hx hw hy

/-- **program 5 (heuristic of program 4) is sound** -/
theorem chkY5x_sound (hC : OneB.Sm.CosOK) {bp0 bp1 : Pp.BP} {F0 F1 : PQ → ℝ → ℝ} (h0 : PSpec bp0 F0) (h1 : PSpec bp1 F1)
    {z0 z1 : ℤ} (hz0p : 0 ≤ z0) (hz : z0 < z1) {single : Bool} {tol : Float} {n d : ℕ} {b : Bv}
    (hb : chkY5x Pgen rules_gen p0_gen bp0 bp1 z0 z1 single tol n d b = true) {x : PQ} {ψ z : ℝ} (hin : InBv b x ψ z)
    (hz0 : (z0 : ℝ) / 2 ^ 28 ≤ z) (hz1 : z ≤ (z1 : ℝ) / 2 ^ 28) (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ Real.pi / 6)
    (hx : ¬ isLat x) (hw : ¬ isLat (circ z ψ)) (hy : single = false → ¬ isLat (x - circ z ψ)) :
    Gs single x (circ z ψ) ≤ Bes.lin (z0 / 2 ^ 28) (z1 / 2 ^ 28) (F0 x ψ) (F1 x ψ) z :=
  P5.chkV_sound hC h0 h1 hz0p hz hb hin hz0 hz1 hψ0 hψ1 hx hw hy

end Z
end SigmaFifteen.FarR.Pair
#print axioms SigmaFifteen.FarR.Pair.Z.chkY5_sound
#print axioms SigmaFifteen.FarR.Pair.Z.chkY5x_sound
