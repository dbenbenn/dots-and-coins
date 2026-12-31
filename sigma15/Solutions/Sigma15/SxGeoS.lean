import Solutions.Sigma15.SxGeoT
/-!
# Up to 16384 tiles: a regular end
Copy of `NumGeoS.lean` for the unit and the accumulators of `SxDef.lean`, made by `native/pairs/clone`.
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.NF
open SigmaFifteen.Num hiding sq
open MeasureTheory SigmaFourteen Pol

variable {tab : ℕ} {b : Box} {C : Cell} {S : Set (PQ × ℝ × ℝ)} {idx : ℕ}
/-- **A regular end**: near the position of the hint there is an angle at which the circle crosses the boundary of the disk, outwards for `sg = 1`, inwards for `sg = 0`. -/
theorem endK_sound' (ht : TabOK tab) (hb : b.OKS S) (hC : C.OK) (hi : idx < 16384) (ha : annIn C idx = true) {sg h : ℕ} (hsg : sg ≤ 1)
    (hk : 1 ≤ endK tab b C (ptX idx) (ptJ idx) (ptN idx) sg h) {η : PQ} {x y p : ℝ} (hη : (η, x, y) ∈ S) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∃ α, |α - rad (posE h x y p)| ≤ rad (endK tab b C (ptX idx) (ptJ idx) (ptN idx) sg h) ∧ GG (C.rr p) α (ptL idx) η = 0 ∧
      (sg = 1 → 0 < VV α (ptL idx) η) ∧ (sg = 0 → VV α (ptL idx) η < 0) := by
  obtain ⟨_, _, _, _, _, _, _, H⟩ := ctxS hb hC hi ha
  exact Ctx.endK_pt (H η x y hη) ht hsg hk hp
end SigmaFifteen.NF
