import Solutions.Sigma15R.BesX
import Solutions.Sigma15R.BesT
import Solutions.Sigma15R.PrYv
/-! # Pairs: soundness of the checker with a cut at `z = 2` -/
set_option autoImplicit false
set_option linter.auxLemma false
noncomputable section
namespace SigmaFifteen.Bes.Q
open MeasureTheory SigmaFourteen SigmaFourteen.Rotlat SigmaFifteen SigmaFifteen.FarR SigmaFifteen.FarR.Pair SigmaFifteen.FarR.Pair.Z
open SigmaFifteen.FarR.OneB (I64)

/-- **the cut keeps soundness**: a point of the box lies in one of the two parts -/
theorem ckCut_sound {ck : Chk} (hS : ChkSound ck) : ChkSound (ckCut ck) := by
  intro bp0 bp1 F0 F1 h0 h1 z0 z1 h2 h3 single tol n d b hb x ψ z hin a1 a2 a3 a4 a5 a6 a7
  simp only [ckCut, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb
  rcases hb with hb | ⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, g1⟩, g2⟩
  · exact hS h0 h1 h2 h3 hb hin a1 a2 a3 a4 a5 a6 a7
  obtain ⟨u, u0, u1, u2, u3, hp, hk⟩ := hin
  have v := abs_le.1 u3
  have E1 : (2 : ℝ) * (((b.c3 - b.h3 + 8589934592) / 2 : ℤ) : ℝ) = b.c3 - b.h3 + 8589934592 := by exact_mod_cast e1
  have E2 : (2 : ℝ) * (((8589934592 - (b.c3 - b.h3)) / 2 : ℤ) : ℝ) = 8589934592 - (b.c3 - b.h3) := by exact_mod_cast e2
  have E3 : (2 : ℝ) * (((8589934592 + (b.c3 + b.h3)) / 2 : ℤ) : ℝ) = 8589934592 + (b.c3 + b.h3) := by exact_mod_cast e3
  have E4 : (2 : ℝ) * (((b.c3 + b.h3 - 8589934592) / 2 : ℤ) : ℝ) = b.c3 + b.h3 - 8589934592 := by exact_mod_cast e4
  rcases le_total (u 3) 8589934592 with hu | hu
  · refine hS h0 h1 h2 h3 g1 ⟨u, u0, u1, u2, ?_, hp, hk⟩ a1 a2 a3 a4 a5 a6 a7
    exact abs_le.2 ⟨by dsimp only; linarith [v.1], by dsimp only; linarith [v.1]⟩
  · refine hS h0 h1 h2 h3 g2 ⟨u, u0, u1, u2, ?_, hp, hk⟩ a1 a2 a3 a4 a5 a6 a7
    exact abs_le.2 ⟨by dsimp only; linarith [v.2], by dsimp only; linarith [v.2]⟩
/-- **halving the refused boxes keeps soundness** -/
theorem ckTry_sound {ck : Chk} (hS : ChkSound ck) : ∀ m v : ℕ, ChkSound (ckTry ck m v)
  | 0, _ => ckCut_sound hS
  | m + 1, v => by
    intro h0 h1 z0 z1 h2 h3 single tol n d b hb x ψ z hin a1 a2 a3 a4 a5 a6 a7
    simp only [ckTry, Bool.or_eq_true, Bool.and_eq_true] at hb
    rcases hb with hb | ⟨g1, g2⟩
    · exact ckCut_sound hS h0 h1 h2 h3 hb hin a1 a2 a3 a4 a5 a6 a7
    · rcases halvesV_cov (v % 3) hin with i | i
      · exact ckTry_sound hS m (v + 1) h0 h1 h2 h3 g1 i a1 a2 a3 a4 a5 a6 a7
      · exact ckTry_sound hS m (v + 1) h0 h1 h2 h3 g2 i a1 a2 a3 a4 a5 a6 a7
theorem chkY5z_sound : ChkSound chkY5z := ckTry_sound (by
  intro _ _ _ _ h0 h1 _ _ h2 h3 _ _ _ _ _ hb _ _ _ hin a b c d e f g; exact chkY5_sound OneB.Sm.cosOK h0 h1 h2 h3 hb hin a b c d e f g) 15 0
end SigmaFifteen.Bes.Q
#print axioms SigmaFifteen.Bes.Q.chkY5z_sound
