import Solutions.Sigma15.NumZS
import Solutions.Sigma15.NumMix
/-!
# The integer checker, first cell of distances: what the strings mean
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs Rule

/-- a cell of distances that may start at `0` -/
structure Cell.OK0 (C : Cell) : Prop where
  is : ∃ rc rho, rho ≤ 2 ^ 27 ∧ rho ≤ rc ∧ rc + rho ≤ 60 * 2 ^ 28 ∧ C = mkCell rc rho
/-- The four strings describe the digits `a p` at the positive distances of the cell (and something at the distance `0`). -/
def S4.SpecP (F : Fmt) (s : S4) (C : Cell) (a : ℝ → ℤ → ℝ) : Prop := ∃ a', s.Spec F a' ∧ ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 < C.rr p → ∀ i, a' p i = a p i

/-- near an edge of the hexagon: only for such a point `y` a neighbor of the origin has an arc at a distance of the cell; the six `l = ptL idx` have length `2` -/
def Near (C : Cell) (y : PQ) : Prop := ∃ idx ∈ nbI, 4 - 2 * ((ptL idx).1 * y.1 + 3 * (ptL idx).2 * y.2) ≤ 2.7 * C.r1

theorem Cell.OK0.r1_nonneg {C : Cell} : 0 ≤ C.r1 := by unfold Cell.r1; positivity
theorem Cell.OK0.rr_mem {C : Cell} (hC : C.OK0) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ C.rr p ∧ C.rr p ≤ C.r1 := by
  obtain ⟨rc, rho, a1, a2, a3, rfl⟩ := hC
  have e : (mkCell rc rho).r0 ≤ (mkCell rc rho).r1 := by
    unfold Cell.r0 Cell.r1; simp only [mkCell, sub', add']; gcongr; omega
  have h0 : 0 ≤ (mkCell rc rho).r0 := by unfold Cell.r0; positivity
  obtain ⟨p0, p1⟩ := hp
  unfold Cell.rr
  constructor
  · have := mul_nonneg (sub_nonneg.2 p1) h0; have := mul_nonneg p0 (h0.trans e); linarith
  · nlinarith [mul_nonneg (sub_nonneg.2 p1) (sub_nonneg.2 e)]
end SigmaFifteen.Num
