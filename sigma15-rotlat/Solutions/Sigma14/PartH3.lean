import Solutions.Sigma14.PartH1
import Solutions.Sigma14.PartH2
/-!
# The circle sums by whole arcs: what the tables must satisfy

`AngOK`: the angle tables; `RecOK`, `BlkOK`: the records of the table of affine upper bounds of a function `f`; `Sym`: the symmetries of `f`.
-/
set_option autoImplicit false
namespace SigmaFourteen.PartH
open MeasureTheory Set

/-- the angle grid: `2^16` steps on `[0, π/6]` -/
noncomputable def th (j : ℕ) : ℝ := j * (Real.pi / 6 / 2 ^ 16)

/-- the windows of 1025 angles hold `cos` and `sin / √3` in units `2^-60` -/
def AngOK (WT : Tr) : Prop :=
  ∀ h < 64, ∀ l ≤ 1024,
    |((tent (trGet WT h) l % 2 ^ 64 : ℕ) : ℝ) / 2 ^ 60 - Real.cos (th (1024 * h + l))| ≤ 1 / 2 ^ 55 ∧
    |((tent (trGet WT h) l / 2 ^ 64 : ℕ) : ℝ) / 2 ^ 60 - Real.sin (th (1024 * h + l)) / √3| ≤ 1 / 2 ^ 55

/-- fields of a record -/
def rW (rc : ℕ) : ℕ := rc % 2 ^ 96
def rb1 (rc : ℕ) : ℕ := rc / 2 ^ 96 % 2 ^ 20
def rb2 (rc : ℕ) : ℕ := rc / 2 ^ 116 % 2 ^ 20
def rl1 (rc : ℕ) : ℕ := rc / 2 ^ 136 % 2 ^ 60
def rh1 (rc : ℕ) : ℕ := rc / 2 ^ 196 % 2 ^ 60
def rl2 (rc : ℕ) : ℕ := rc / 2 ^ 256 % 2 ^ 60
def rh2 (rc : ℕ) : ℕ := rc / 2 ^ 316

/-- a record bounds `f` by an affine function on its box `[lo1, hi1] × [lo2, hi2]` widened by `ρ`, `ρ/√3` -/
def RecOK (f : PQ → ℝ) (ρ : ℝ) (rc : ℕ) : Prop :=
  ∀ x : PQ, ((rl1 rc : ℝ) - 192 * 2 ^ 46) / 2 ^ 46 - ρ ≤ x.1 → x.1 ≤ ((rh1 rc : ℝ) - 192 * 2 ^ 46) / 2 ^ 46 + ρ →
    ((rl2 rc : ℝ) - 192 * 2 ^ 46) / 2 ^ 46 - ρ / √3 ≤ x.2 → x.2 ≤ ((rh2 rc : ℝ) - 192 * 2 ^ 46) / 2 ^ 46 + ρ / √3 →
    f x ≤ ((rW rc : ℝ) + 256 * (((rb1 rc : ℝ) - 2 ^ 19) * (2 ^ 46 * x.1 + 192 * 2 ^ 46 - rl1 rc) +
      ((rb2 rc : ℝ) - 2 ^ 19) * (2 ^ 46 * x.2 + 192 * 2 ^ 46 - rl2 rc))) / (2 ^ 46 * (3072 * 2 ^ 16))

/-- all records of the blocks are correct or empty -/
def BlkOK (f : PQ → ℝ) (ρ : ℝ) (BT : Tr) : Prop :=
  ∀ b < 8192, ∀ i < 64, trec (trGet BT b) i = 0 ∨ RecOK f ρ (trec (trGet BT b) i)

/-- the symmetries of the torus functions `K` and `E`: the lattice, the rotation by `60°` and the reflection -/
structure Sym (f : PQ → ℝ) : Prop where
  lat : ∀ (x : PQ) (i j : ℤ), f (x + latPt i j) = f x
  rot : ∀ x : PQ, f ((x.1 + 3 * x.2) / 2, (x.2 - x.1) / 2) = f x
  ref : ∀ x : PQ, f (x.1, -x.2) = f x

end SigmaFourteen.PartH
