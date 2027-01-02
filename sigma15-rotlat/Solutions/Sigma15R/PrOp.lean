import Solutions.Sigma15R.PrK
import Solutions.Sigma15R.PrTp
import Solutions.Sigma15R.PpT
/-! # Pairs: the check `H ≤ P` on boxes of torus × angle × z, and the recursion over boxes (program, no Mathlib)

A box: centers and half widths in units `2^-32` of `x₁`, `x₂` (PQ), `v = ψ/π` and `z`.
On a box the three corners (or one) are bounded by `κ/6 · R.up / 2^8` (`cellP`), the two node polynomials by `tpTM` (values `/32`),
interpolated linearly in `z` between the nodes `z0/2^28` and `z1/2^28`; the check compares the two affine forms on the cube. -/
set_option autoImplicit false
namespace SigmaFifteen.FarR.Pair
open SigmaFifteen.FarR.OneB (I64)

/-- a box, unit `2^-32` -/
structure Bx where
  x1 : Int
  h1 : Int
  x2 : Int
  h2 : Int
  v : Int
  hv : Int
  z : Int
  hz : Int
deriving Inhabited, Repr

/-- the interpolation parameter `s = (z - z0/2^28)/((z1 - z0)/2^28)` on the box, `z = (zc + hz t₃)/2^32` -/
def sTM (zc hz z0 z1 : Int) : TM :=
  let d := 16 * (z1 - z0)
  let c := (67108864 * (zc - 16 * z0)) / d
  let l := (67108864 * hz) / d
  if h : 0 < d ∧ rng BB c = true ∧ rng BB l = true then
    ⟨ofR c h.2.1, TM.zz, TM.zz, TM.zz, ofR l h.2.2, ⟨2, by decide⟩, true⟩
  else TM.bad

/-- `κ · 10^6` lies in `[kLo, kHi]` -/
def kLo : Int := 17320508074
def kHi : Int := 17320508076
/-- `32 · 1536 · 10^6` -/
def aK : Int := 49152000000
/-- at the constant `k` (`κ = k / 10^6`): `aK (L - r_L) - k (R + r_R) ≥ 0` on the cube -/
def geqK (L R : TM) (k : Int) : Bool :=
  let d := fun (a b : I64 BB) => (aK * a.z - k * b.z).natAbs
  decide (aK * L.c.z - k * R.c.z - (d L.l0 R.l0 + d L.l1 R.l1 + d L.l2 R.l2 + d L.l3 R.l3 : Nat) - aK * L.r.z - k * R.r.z ≥ 0)
/-- `κ/6 · R.up / 2^8 ≤ 32 · (lower end of L)` on the cube -/
def geq (L R : TM) : Bool := L.ok && R.ok && decide (0 ≤ R.r.z) && geqK L R kLo && geqK L R kHi
/-- the margin of `geq` at `κ ≈ kLo`, in units of `H` (for statistics) -/
def gapK (L R : TM) : Float :=
  let d := fun (a b : I64 BB) => (aK * a.z - kLo * b.z).natAbs
  Float.ofInt (aK * L.c.z - kLo * R.c.z - (d L.l0 R.l0 + d L.l1 R.l1 + d L.l2 R.l2 + d L.l3 R.l3 : Nat) - aK * L.r.z - kLo * R.r.z) / 1536.0e6 / 67108864.0

/-- the forms of a box -/
@[inline] def Bx.X1 (b : Bx) : TM := xTM 0 b.x1 b.h1
@[inline] def Bx.X2 (b : Bx) : TM := xTM 1 b.x2 b.h2
@[inline] def Bx.Ps (b : Bx) : TM := psiTM b.v b.hv
@[inline] def Bx.W (b : Bx) : TM × TM := wTM b.v b.hv b.z b.hz
@[inline] def Bx.Z (b : Bx) : TM := zTM b.z b.hz

/-- the two polynomials of the nodes on a box, interpolated -/
def lerp (bp0 bp1 : Pp.BP) (z0 z1 : Int) (b : Bx) : Option TM :=
  match Pp.tpTM bp0 b.X1 b.X2 b.Ps, Pp.tpTM bp1 b.X1 b.X2 b.Ps with
  | some T0, some T1 => some (T0.add ((sTM b.z b.hz z0 z1).mul (T1.sub T0)))
  | _, _ => none

section
variable (Pf : Array Act → Pos → TM → Prop) (H : ∀ A, Rules A (Pf A)) (h0 : ∀ A, Pf A p0 (TM.cst TM.zz))

/-- the bound of the corners on a box -/
def boxR (single : Bool) (tol : Float) (b : Bx) : Option TM :=
  match cellP Pf H h0 b.X1 b.X2 b.W.1 b.W.2 b.Z single tol with
  | some c => some c.R
  | none => none

/-- **the check of one box** -/
def boxOK (bp0 bp1 : Pp.BP) (z0 z1 : Int) (single : Bool) (tol : Float) (b : Bx) : Bool :=
  match lerp bp0 bp1 z0 z1 b with
  | some L => match cellP Pf H h0 b.X1 b.X2 b.W.1 b.W.2 b.Z single tol with
    | some c => geq L c.R
    | none => false
  | none => false

/-- the two halves of a box in direction `k` (they cover it, also for odd half widths) -/
def Bx.halves (b : Bx) (k : Nat) : Bx × Bx :=
  match k with
  | 0 => let h := (b.h1 + 1) / 2; ({b with x1 := b.x1 - h, h1 := h}, {b with x1 := b.x1 + h, h1 := h})
  | 1 => let h := (b.h2 + 1) / 2; ({b with x2 := b.x2 - h, h2 := h}, {b with x2 := b.x2 + h, h2 := h})
  | 2 => let h := (b.hv + 1) / 2; ({b with v := b.v - h, hv := h}, {b with v := b.v + h, hv := h})
  | _ => let h := (b.hz + 1) / 2; ({b with z := b.z - h, hz := h}, {b with z := b.z + h, hz := h})

/-- **the recursion**: the box passes, or both halves pass (the direction `sp b` is a free choice) -/
def chk (bp0 bp1 : Pp.BP) (z0 z1 : Int) (single : Bool) (tol : Float) (sp : Bx → Nat) : Nat → Bx → Bool
  | 0, b => boxOK Pf H h0 bp0 bp1 z0 z1 single tol b
  | d + 1, b => boxOK Pf H h0 bp0 bp1 z0 z1 single tol b ||
      (let p := b.halves (sp b); chk bp0 bp1 z0 z1 single tol sp d p.1 && chk bp0 bp1 z0 z1 single tol sp d p.2)
end
end SigmaFifteen.FarR.Pair
