import Solutions.Sigma15R.OneDens
import Solutions.Sigma15R.OneCoreB
import Solutions.Sigma14R.RI
/-! # One far partner: the interface between the bounds of cells (program) and the check of the polynomial

`FS`, `FB`: the functions on the torus whose circle means are `s3` and `nb`.
`BoxOK F D cv`: the corner values `cv b` of a box bound `F` on the box by bilinear interpolation, in units `κ / D`.
`ConeOK F D cc`: the same on the part of the box in the thin cone `k` (slopes `x₂ / x₁ ∈ [k, k + 1] / 768`). -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.FarR.OneB
open SigmaFourteen SigmaFourteen.Rotlat SigmaFifteen

/-- the function of `s3` -/
def FS (x : PQ) : ℝ := FF pS qS x / (13 * 2 ^ 20)
/-- the function of `nb` -/
def FB (x : PQ) : ℝ := FF 0 kB x / 2 ^ 20

/-- the closed box `b` (units `2^-16`) -/
def inBx (b : Bx) (x : PQ) : Prop :=
  (b.x0.z : ℝ) ≤ 65536 * x.1 ∧ 65536 * x.1 ≤ b.x1.z ∧ (b.y0.z : ℝ) ≤ 65536 * x.2 ∧ 65536 * x.2 ≤ b.y1.z
/-- bilinear interpolation of the corner values `(lo,lo), (hi,lo), (lo,hi), (hi,hi)` -/
def bilR (b : Bx) (r : R4) (x : PQ) : ℝ :=
  bil ((65536 * x.1 - b.x0.z) / (b.x1.z - b.x0.z)) ((65536 * x.2 - b.y0.z) / (b.y1.z - b.y0.z)) r.va.z r.vb.z r.vc.z r.vd.z
/-- the thin cone `k` at the lattice point `0` -/
def inCone (k : ℕ) (x : PQ) : Prop := (k : ℝ) * x.1 ≤ 768 * x.2 ∧ 768 * x.2 ≤ ((k : ℝ) + 1) * x.1

/-- the fundamental triangle -/
def tri (x : PQ) : Prop := 0 ≤ x.2 ∧ 3 * x.2 ≤ x.1 ∧ x.1 ≤ 1
/-- what is proved of the program on boxes (points of the triangle) -/
def BoxOK (F : PQ → ℝ) (D : ℝ) (cv : Bx → Option R4) : Prop :=
  ∀ b r, cv b = some r → b.x0.z < b.x1.z → b.y0.z < b.y1.z → ∀ x, inBx b x → tri x → x ≠ 0 → F x ≤ κ * bilR b r x / D
/-- and on cones -/
def ConeOK (F : PQ → ℝ) (D : ℝ) (cc : Bx → ℕ → Option R4) : Prop :=
  ∀ b k r, cc b k = some r → b.x0.z < b.x1.z → b.y0.z < b.y1.z → ∀ x, inBx b x → inCone k x → tri x → x ≠ 0 → F x ≤ κ * bilR b r x / D

/-- the cone `k` as a program -/
def coneG (iv : I64 1024 → I64 1024 → Nd → Nat → I64 5120 → I64 5120 → I64 5120 → I64 5120 → Bx → UInt8 → Option Res) (T : Array (Option Nd)) (b : Bx) (k : Nat) : Option R4 :=
  match I64.ofI? 1024 (by decide) (k : Int), I64.ofI? 1024 (by decide) ((k + 1 : Nat) : Int) with
  | some k0, some k1 => boxG (iv k0 k1) T b
  | _, _ => none
/-- the parameters of the runs -/
def parS : Par := ⟨0.0003, 0.01, 3, 10⟩
def parB : Par := ⟨0.0003, 0.01, 3, 10⟩
def cvS : Bx → Option R4 := boxS parS mkTab
def ccS : Bx → Nat → Option R4 := coneG (coneS parS) mkTab
def cvB : Bx → Option R4 := boxB parB mkTab
def ccB : Bx → Nat → Option R4 := coneG (coneB parB) mkTab
end SigmaFifteen.FarR.OneB
