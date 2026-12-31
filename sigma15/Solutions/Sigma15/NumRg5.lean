import Solutions.Sigma15.NumRg3
import Solutions.Sigma15.NumRg4
/-!
# The integer checker: one step of the first pass
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num.Rg
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {E : Ω → PQ} {S : Set (PQ × ℝ × ℝ)} {φ : Ω → ℝ × ℝ}
variable {tab : ℕ} {b : Box} {C : Cell} {F : Fmt}

theorem dstep_step (ht : TabOK tab) (hb : b.OKS S) (hL : Law μ S E φ) (hC : C.OK) (hF : F.OK) {k h : ℕ} {s : DS} (h1 : (dstep tab b C F k h s).ok = true) :
    ∃ g, gi g = rf h 0 14 ∧ StepOK F C μ E (Yof S) k g s (dstep tab b C F k h s) := by
  unfold dstep at h1 ⊢; beta_reduce at h1 ⊢
  cases hc : Nat.beq (rf h 14 2) 1
  · rw [hc] at h1; exact dcru_step ht hb hL hC hF h1
  · rw [hc] at h1; exact dreg_step ht hb hL hC hF h1
end SigmaFifteen.Num.Rg
