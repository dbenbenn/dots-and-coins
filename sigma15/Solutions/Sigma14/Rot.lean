import Definitions.Def_SigmaFourteen
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
/-! Rotations in the coordinates `(p, q)`. -/
namespace SigmaFourteen

/-- Rotation by `α` in the coordinates `(p, q)`. -/
noncomputable def rot (α : ℝ) (x : PQ) : PQ :=
  (Real.cos α * x.1 - √3 * Real.sin α * x.2, Real.sin α * x.1 / √3 + Real.cos α * x.2)

end SigmaFourteen
