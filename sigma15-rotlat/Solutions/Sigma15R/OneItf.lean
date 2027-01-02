import Solutions.Sigma15R.OneSemA
/-! # One far partner: the interface between the interval programs and the assembly

For a frame `k < 12` (the map `gF k`), a point `x` and `t ∈ [0, 1/3]`: the partner `j < 7` is `c = x + off j`, `a = aa (gF k) t c`, `w = 1 + 3 t²`.
- `KillP`: the partner makes `M = 0` in the direction `t`.
- `IrrP`: the region of the partner begins beyond the bands.
- `IvSound Φ Sc Ω Pm iv b`: what the interval program `iv` proves on the box `b`, for the points of `Ω`: a value `r` bounds the integral of `Φ (gF k x)` over the interval
  (the integral is at most `bilR b r x / Sc`; `Sc = 12 · 2^34` for `F_S`, `12 · 2^38` for `F_B`), and a split mask `m'` satisfies the predicate `Pm` of the masks. -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.FarR.OneB
open SigmaFourteen SigmaFourteen.Rotlat SigmaFifteen

/-- `w` -/
def wt (t : ℝ) : ℝ := 1 + 3 * t ^ 2
/-- the partner `j` kills `M` in the direction `t` -/
def KillP (k : ℕ) (x : PQ) (t : ℝ) (j : ℕ) : Prop := √(wt t) * nsq (x + off j) < aa (gF k) t (x + off j)
/-- the partner `j` does not kill `M` -/
def NoKillP (k : ℕ) (x : PQ) (t : ℝ) (j : ℕ) : Prop := aa (gF k) t (x + off j) ≤ √(wt t) * nsq (x + off j)
/-- the region of the partner `j` begins beyond the bands -/
def IrrP (k : ℕ) (x : PQ) (t : ℝ) (j : ℕ) : Prop :=
  ∀ σ : ℝ, 0 < σ → nsq (x + off j) ≤ σ * aa (gF k) t (x + off j) → min ((1 + 3 / 36) / wt t) 1 ≤ σ ^ 2

/-- the bit of the partner `j` in a mask -/
def bitJ (j : ℕ) : UInt8 := (1 : UInt8) <<< (UInt8.ofNat j)
/-- the mask predicate of `F_S`: the partners outside the mask are irrelevant on the interval `[j₀, j₁] / 3072` -/
def PmS (Ω : Set PQ) (k : ℕ) (j0 j1 : ℤ) (m : UInt8) : Prop :=
  ∀ x ∈ Ω, ∀ t : ℝ, (j0 : ℝ) / 3072 ≤ t → t ≤ (j1 : ℝ) / 3072 → ∀ j < 7, m &&& bitJ j = 0 → IrrP k x t j
/-- no condition (`F_B`, where masks are hints only) -/
def PmT (_k : ℕ) (_j0 _j1 : ℤ) (_m : UInt8) : Prop := True

/-- the frame `k` as in `frs` -/
def frm (k : ℕ) : Fr := frs.getD k fr0

/-- the type of interval programs -/
abbrev IvProg := Nd → Nat → I64 5120 → I64 5120 → I64 5120 → I64 5120 → Bx → UInt8 → Option Res

/-- **what an interval program proves** on the box `b` for the points of `Ω` -/
def IvSound (Φ : PQ → ℝ → ℝ) (Sc : ℝ) (Ω : Set PQ) (Pm : ℕ → ℤ → ℤ → UInt8 → Prop) (iv : IvProg) (b : Bx) : Prop :=
  ∀ k < 12, ∀ (n : Nd) (lev : ℕ) (m : UInt8) (res : Res), NdOK n → Pm k n.j0.z n.j1.z m →
    iv n lev (vat (frm k).A1 (frm k).B1 n.j0) (vat (frm k).A2 (frm k).B2 n.j0) (vat (frm k).A1 (frm k).B1 n.j1) (vat (frm k).A2 (frm k).B2 n.j1) b m = some res →
    (∀ r, res = .val r → ∀ x ∈ Ω, ∫ t in ((n.j0.z : ℝ) / 3072)..((n.j1.z : ℝ) / 3072), Φ (gF k x) t ≤ bilR b r x / Sc) ∧
    (∀ m', res = .split m' → Pm k n.j0.z n.j1.z m')

/-- the points of a box -/
def OmB (b : Bx) : Set PQ := {x | inBx b x ∧ tri x ∧ x ≠ 0}
/-- the points of a box in the cone `k` -/
def OmC (b : Bx) (k : ℕ) : Set PQ := {x | inBx b x ∧ inCone k x ∧ tri x ∧ x ≠ 0}
end SigmaFifteen.FarR.OneB
