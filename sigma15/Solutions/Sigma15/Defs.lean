import Definitions.Def_BundoNakai
import Solutions.Sigma14.PartB1
import Mathlib.MeasureTheory.Integral.Bochner.Set
/-!
# Fifteen points: definitions

Coordinates `(p, q) = (x₁, x₂ / √3)` and areas divided by `√3`, as in `SigmaFourteen`.
For a partner at `x` (relative to the point considered) and a point `y` of the hexagon outside the unit disk:
`fM x y = 1` if the region of the partner reaches the unit circle in the direction of `y`, `fN x y = 1` if it contains `y`.
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen
open MeasureTheory SigmaFourteen

/-- The points whose direction is at least as near to `0` as to every point of `x + Λ`. -/
def WM (x : PQ) : Set PQ := {y | ∀ i j : ℤ, 2 * ip y (x + latPt i j) ≤ √(nsq y) * nsq (x + latPt i j)}

open Classical in
/-- `1` if the region of `x` reaches the unit circle in the direction of `y`. -/
def fM (x y : PQ) : ℝ := if y ∈ WM x then 1 else 0

open Classical in
/-- `1` if the region of `x` contains `y`. -/
def fN (x y : PQ) : ℝ := if y ∈ W x then 1 else 0

/-- `D = M - N` (index `0`) and `N` (index `1`). -/
def fDN (i : Fin 2) (x y : PQ) : ℝ := if i = 0 then fM x y - fN x y else fN x y

/-- A quadratic `c0 + cM M + cN N + cMM M² + cMN M N + cNN N²` with rational coefficients. -/
structure Quad where
  /-- constant -/
  c0 : ℚ
  /-- coefficient of `M` -/
  cM : ℚ
  /-- coefficient of `N` -/
  cN : ℚ
  /-- coefficient of `M²` -/
  cMM : ℚ
  /-- coefficient of `M N` -/
  cMN : ℚ
  /-- coefficient of `N²` -/
  cNN : ℚ

namespace Quad
/-- the value -/
def eval (q : Quad) (M N : ℚ) : ℚ := q.c0 + q.cM * M + q.cN * N + q.cMM * M ^ 2 + q.cMN * (M * N) + q.cNN * N ^ 2

/-- `q(M, N) ≤ [N ≥ 1]` for all counts that can occur among `n` points without a hole. -/
def Valid (n : ℕ) (q : Quad) : Prop :=
  ∀ M ∈ Finset.Icc 1 (n - 1), ∀ N ∈ Finset.range (M + 1), q.eval M N ≤ if N = 0 then 0 else 1

instance (n : ℕ) (q : Quad) : Decidable (q.Valid n) := by unfold Valid; infer_instance

/-- The coefficients of a pair of partners in terms of `D` and `N`. -/
def K (q : Quad) (i j : Fin 2) : ℝ :=
  if i = 0 then (if j = 0 then 2 * q.cMM else 2 * q.cMM + q.cMN)
  else (if j = 0 then 2 * q.cMM + q.cMN else 2 * (q.cMM + q.cMN + q.cNN))
end Quad

/-- The part of the hexagon with `b l ≤ |y|² < b (l + 1)`. -/
def Band (b : ℕ → ℝ) (l : ℕ) : Set PQ := {y | y ∈ Hex ∧ b l ≤ nsq y ∧ nsq y < b (l + 1)}

/-- The open unit disk. -/
def Disk : Set PQ := {y | nsq y < 1}

/-- One-distance mean of `f` over the rotations, integrated over `R`. -/
def mean1 (f : PQ → PQ → ℝ) (R : Set PQ) (r : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), ∫ y in R, f (circ r α) y

/-- Pair mean of `f` and `g`: partners at distances `r` and `s` that are seen under the angle `θ`. -/
def mean2 (f g : PQ → PQ → ℝ) (R : Set PQ) (r s θ : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), ∫ y in R, f (circ r α) y * g (circ s (α + θ)) y

/-- The contribution of one partner. -/
def Sterm (L : ℕ) (b : ℕ → ℝ) (q : ℕ → Quad) (r : ℝ) : ℝ :=
  ∑ l ∈ Finset.range L, (((q l).cM + (q l).cMM : ℝ) * mean1 fM (Band b l) r +
    ((q l).cN + (q l).cMN + (q l).cNN : ℝ) * mean1 fN (Band b l) r)

/-- The contribution of an (unordered) pair of partners. -/
def Vterm (L : ℕ) (b : ℕ → ℝ) (q : ℕ → Quad) (r s θ : ℝ) : ℝ :=
  ∑ l ∈ Finset.range L, ∑ i, ∑ j, (q l).K i j * mean2 (fDN i) (fDN j) (Band b l) r s θ

/-- The constant of one point: the area of the disk and the constant terms. -/
def Cterm (L : ℕ) (b : ℕ → ℝ) (q : ℕ → Quad) : ℝ :=
  volume.real Disk + ∑ l ∈ Finset.range L, ((q l).c0 : ℝ) * volume.real (Band b l)

/-- The function of the three sides whose negativity is the certificate (one half of `Phi` in `box/`).
`S` bounds the one-partner term, `T r s θ` the pair term (used for `s ≤ r` only). -/
def Phi (n : ℕ) (c : PartB.Cert) (C0 : ℝ) (S : ℝ → ℝ) (T : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) : ℝ :=
  3 * (C0 + c.C) / ((n - 1) * (n - 2)) + ((S x + c.dg x) + (S y + c.dg y) + (S z + c.dg z)) / (n - 2) +
    ((c.P x y (PartB.cosl x y z) + T x y (Real.arccos (PartB.cosl x y z)) / 2) +
      (c.P x z (PartB.cosl x z y) + T x z (Real.arccos (PartB.cosl x z y)) / 2) +
      (c.P y z (PartB.cosl y z x) + T y z (Real.arccos (PartB.cosl y z x)) / 2))

/-- **Everything that tables and certificate have to supply** for `n` points; `κ` is a unit of area. -/
structure Facts (n L : ℕ) (b : ℕ → ℝ) (q : ℕ → Quad) (c : PartB.Cert) (κ C0 : ℝ) (S : ℝ → ℝ) (T : ℝ → ℝ → ℝ → ℝ) : Prop where
  /-- the unit is positive -/
  unit : 0 < κ
  /-- the bands start at the unit circle -/
  start : 1 ≤ b 0
  /-- and are in order -/
  mono : Monotone b
  /-- the finite check of the quadratics -/
  valid : ∀ l < L, (q l).Valid n
  /-- the certificate has the mode `0` -/
  modes : 0 < c.NM
  /-- the constant -/
  const : κ * (2 * (n - 1) / n - Cterm L b q) ≤ C0
  /-- one-distance means -/
  one : ∀ r : ℝ, 0 < r → r ≤ 4 * (n - 1) → -(κ * Sterm L b q r) ≤ S r
  /-- pair means -/
  pair : ∀ r s θ : ℝ, 0 < s → s ≤ r → r ≤ 4 * (n - 1) → 0 ≤ θ → θ ≤ Real.pi → -(κ * Vterm L b q r s θ) ≤ T r s θ
  /-- the triangle inequality of the certificate -/
  tri : ∀ x y z : ℝ, 0 < z → z ≤ y → y ≤ x → x ≤ 4 * (n - 1) → x ≤ y + z → Phi n c C0 S T x y z < 0

end SigmaFifteen
