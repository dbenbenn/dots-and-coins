import Solutions.Sigma15R.Copy
import Solutions.Sigma15.OneRule
/-! # The far field: what has to be proved, and the interfaces of the parts

Unit: `κ = 10000 √3`; `s3`, `v3`, `nb` are in the units of `box/train2.py` (twice the unit of `Phi`). -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.FarR
open MeasureTheory SigmaFourteen Finset SigmaFifteen SigmaFifteen.One

def κ : ℝ := 10000 * √3
/-- one far partner -/
def s3 (r : ℝ) : ℝ := -(2 / 13 * (κ * Sterm 3 b15 q15 r))
/-- two partners, at least one far -/
def v3 (r s θ : ℝ) : ℝ := -(κ * Vterm 3 b15 q15 r s θ)
/-- the products `N N'`, bounded by one of them -/
def nb (r : ℝ) : ℝ := κ * ∑ l ∈ range 3, |(q15 l).K 1 1| * mean1 fN (Band b15 l) r

/-- the third side of a triangle with two sides and the angle between them -/
def opp (r s θ : ℝ) : ℝ := √(r ^ 2 + s ^ 2 - 2 * r * s * Real.cos θ)
/-- the angle between the sides `x` and `y`, opposite to `z` -/
def ang (x y z : ℝ) : ℝ := Real.arccos (PartB.cosl x y z)

/-- a step function given by cells `(z0, z1, v)`: distances in units `2^-28`, values in units `2^-16` -/
def InCell (c : ℕ × ℕ × ℤ) (z : ℝ) : Prop := (c.1 : ℝ) / 2 ^ 28 ≤ z ∧ z ≤ (c.2.1 : ℝ) / 2 ^ 28

/-- **The far bounds** that the triangles need. `E`, `J` : lists of cells of the near distance. Numbers in units `2^-16`. -/
structure FarBounds (t1 t2 t3 B : ℤ) (E J : List (ℕ × ℕ × ℤ)) : Prop where
  one1 : ∀ r : ℝ, 56 < r → s3 r ≤ t1 / 2 ^ 16
  one2 : ∀ r : ℝ, 56 < r → s3 r + nb r / 2 ≤ t2 / 2 ^ 16
  one3 : ∀ r : ℝ, 56 < r → s3 r + nb r ≤ t3 / 2 ^ 16
  rem : ∀ r : ℝ, 56 < r → nb r ≤ B / 2 ^ 16
  pair : ∀ c ∈ E, ∀ z : ℝ, InCell c z → ∀ r θ : ℝ, 56 < r → s3 r + v3 r z θ ≤ c.2.2 / 2 ^ 16
  two : ∀ c ∈ J, ∀ z : ℝ, InCell c z → ∀ x y : ℝ, 56 < y → y ≤ x → x ≤ y + z →
    s3 x + s3 y + v3 x z (ang x z y) + v3 y z (ang y z x) + v3 x y (ang x y z) ≤ c.2.2 / 2 ^ 16

/-! ### Bessel series -/
/-- the Bessel function `J_m` -/
def BJ (m : ℕ) (x : ℝ) : ℝ := (2 * Real.pi)⁻¹ * ∫ τ in (0 : ℝ)..(2 * Real.pi), Real.cos (m * τ - x * Real.sin τ)
/-- the wave numbers: `N = 12 |q|^2` for `q` in the dual lattice, `N` a multiple of 4 -/
def wn (N : ℕ) : ℝ := 2 * Real.pi * √((N : ℝ) / 12)
/-- one-partner series: terms `(N, c)`, constant `c0` -/
def ser1 (c0 : ℝ) (l : List (ℕ × ℝ)) (r : ℝ) : ℝ := c0 + (l.map fun t => t.2 * BJ 0 (wn t.1 * r)).sum
/-- pair series: terms `(N, m, c)`, constant `c0` (all other terms with `N = 0` vanish in the mean) -/
def ser2 (c0 : ℝ) (l : List (ℕ × ℕ × ℝ)) (r φ : ℝ) : ℝ := c0 + (l.map fun t => t.2.2 * BJ t.2.1 (wn t.1 * r) * Real.cos (t.2.1 * φ)).sum
end SigmaFifteen.FarR
