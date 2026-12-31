import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Mean shortfall and mean excess for the averaged inequality behind `σ ≥ 14`

The point `(x₁, x₂)` of the plane is written `(p, q)` with `p = x₁` and `q = x₂ / √3`. In these coordinates the squared
norm is `p² + 3q²`, the triangular lattice `ℤ(2, 0) + ℤ(1, √3)` consists of integer points, and areas are divided
by `√3`.
-/

noncomputable section

namespace SigmaFourteen

open MeasureTheory

/-- The plane in the coordinates `(p, q) = (x₁, x₂ / √3)`. -/
abbrev PQ := ℝ × ℝ

/-- The squared Euclidean norm in the coordinates `(p, q)`. -/
def nsq (y : PQ) : ℝ := y.1 ^ 2 + 3 * y.2 ^ 2

/-- The Euclidean inner product in the coordinates `(p, q)`. -/
def ip (y c : PQ) : ℝ := y.1 * c.1 + 3 * (y.2 * c.2)

/-- The point `i (2, 0) + j (1, 1)` of the triangular lattice (`(2, 0)` and `(1, √3)` in the usual coordinates). -/
def latPt (i j : ℤ) : PQ := (2 * (i : ℝ) + j, (j : ℝ))

/-- The Voronoi cell of `0`: the closed regular hexagon of inradius `1`. -/
def Hex : Set PQ := {y | ∀ i j : ℤ, 2 * ip y (latPt i j) ≤ nsq (latPt i j)}

/-- The points nearer to `0` than to every point of `x + Λ`. -/
def W (x : PQ) : Set PQ := {y | ∀ i j : ℤ, 2 * ip y (x + latPt i j) < nsq (x + latPt i j)}

/-- The square `1 + 2 · 3/100` of the radius at which the price of a direction is capped. -/
def cap : ℝ := 53 / 50

/-- The part of the hexagon inside the circle of squared radius `cap`. -/
def Core : Set PQ := {y | y ∈ Hex ∧ nsq y ≤ cap}

/-- The shortfall region of `x`: the points `y` of `Core` outside the open unit disk and outside `W x` whose direction
`y / |y|` is at least as near to `0` as to every point of `x + Λ`. -/
def KSet (x : PQ) : Set PQ :=
  {y | y ∈ Core ∧ 1 ≤ nsq y ∧ (∀ i j : ℤ, 2 * ip y (x + latPt i j) ≤ √(nsq y) * nsq (x + latPt i j)) ∧ y ∉ W x}

/-- The excess region of `x`: the points of the hexagon in `W x` outside the circle of squared radius `cap`. -/
def ESet (x : PQ) : Set PQ := {y | y ∈ Hex ∧ cap < nsq y ∧ y ∈ W x}

/-- The shortfall (area of `KSet x`). -/
def K (x : PQ) : ℝ := volume.real (KSet x)

/-- The excess (area of `ESet x`). -/
def E (x : PQ) : ℝ := volume.real (ESet x)

/-- The point at distance `r` from `0` in the direction of angle `α`. -/
def circ (r α : ℝ) : PQ := (r * Real.cos α, r * Real.sin α / √3)

/-- The mean of the shortfall over the circle of radius `r`. -/
def Kbar (r : ℝ) : ℝ := (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), K (circ r α)

/-- The mean of the excess over the circle of radius `r`. -/
def Ebar (r : ℝ) : ℝ := (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), E (circ r α)

/-- One thirteenth of the budget of a point: `(|Core| - 13/7) / 13`. -/
def budget : ℝ := (volume.real Core - 13 / 7) / 13

end SigmaFourteen
