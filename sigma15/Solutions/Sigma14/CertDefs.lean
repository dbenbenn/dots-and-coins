import Definitions.Def_SigmaFourteen
/-! Cells, sectors and symmetries. -/
namespace SigmaFourteen
open MeasureTheory

/-- The direction (1, v) -/
def dir (v : ℝ) : PQ := (1, v)
/-- Closed cone of the directions v1 ≤ υ ≤ v2 (in the half plane p > 0) -/
def Cone (v1 v2 : ℝ) : Set PQ := {y | 0 < y.1 ∧ v1 * y.1 ≤ y.2 ∧ y.2 ≤ v2 * y.1}
/-- The sector of 30 degrees -/
def Sec : Set PQ := Cone 0 (1 / 3)
/-- The rotation by -60 degrees. -/
noncomputable def rotL (x : PQ) : PQ := ((x.1 + 3 * x.2) / 2, (x.2 - x.1) / 2)
/-- The reflection `q ↦ -q`. -/
def refL (x : PQ) : PQ := (x.1, -x.2)

/-- The shortfall region for an arbitrary set `D` of copies. -/
def KD (D : Set PQ) : Set PQ :=
  {y | y ∈ Core ∧ 1 ≤ nsq y ∧ (∀ z ∈ D, 2 * ip y z ≤ √(nsq y) * nsq z) ∧ ∃ z ∈ D, nsq z ≤ 2 * ip y z}
/-- The excess region for an arbitrary set `D` of copies. -/
def ED (D : Set PQ) : Set PQ := {y | y ∈ Hex ∧ cap < nsq y ∧ ∀ z ∈ D, 2 * ip y z < nsq z}

end SigmaFourteen
