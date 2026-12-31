/-!
# The one-partner bound by arcs (compiled, no Mathlib): table of arccos, tangents and chords
Scales: lengths `2^-25`, squares of lengths `2^-50`, cosines `2^-30`; arcs `h/π` in units `1/(3·2^32)`: the table angle `k` (`θ = π k / (2 NT)`) is `k·2^16`.
Floating point numbers only choose table indices and decide on refinement; whatever they say, the result is a bound.
-/
set_option autoImplicit false
namespace SigmaFifteen.One
/-! constants: big literals are parsed at run time wherever they stand in the code -/
@[noinline] def c512 : Nat := 17179869184
@[noinline] def c256 : Nat := 8589934592
@[noinline] def cHalf : Nat := 6442450944
@[noinline] def p50 : Nat := 1125899906842624
@[noinline] def f1073741824_0 : Float := 1073741824.0
@[noinline] def f62582_27770646 : Float := 62582.27770646
@[noinline] def f2_0 : Float := 2.0
@[noinline] def f1_0 : Float := 1.0
@[noinline] def f16_0 : Float := 16.0
@[noinline] def f0_001 : Float := 0.001
@[noinline] def f65536_0 : Float := 65536.0
@[noinline] def f6_0 : Float := 6.0
@[noinline] def f4101417503_0 : Float := 4101417503.0

def NT : Nat := 98304
/-- the difference of two natural numbers, without sign -/
@[inline] def dist (a b : Nat) : Nat := if a ≤ b then b - a else a - b

/-! ### Table of arccos -/
/-- `cl ≤ 2^30 cos θ_k ≤ cu`; `sg`: slope `12·2^14/(π sin θ_k)`; `z`: the tangent at `k` is above arccos up to `z` -/
structure Tab where
  cl : Array Nat
  cu : Array Nat
  sg : Array Nat
  z : Array Nat
deriving Inhabited

@[inline] def acosIdx (x : Nat) : Nat := if x ≥ 1073741824 then 0 else
  (Float.acos (x.toUInt64.toFloat / f1073741824_0) * f62582_27770646).floor.toUInt64.toNat
/-- an estimate of the arc, only for the decision on refinement -/
@[inline] def acosEst (x : Nat) : Nat := if x ≥ 1073741824 then 0 else
  (Float.acos (x.toUInt64.toFloat / f1073741824_0) * f4101417503_0).toUInt64.toNat
/-- an index with `cu ≤ x`: `arccos x ≤ θ` -/
@[inline] def idxUp (T : Tab) (x : Nat) : Nat :=
  let k := acosIdx x
  if k ≤ NT && T.cu[k]! ≤ x then k else if k + 1 ≤ NT && T.cu[k+1]! ≤ x then k + 1 else if k + 2 ≤ NT && T.cu[k+2]! ≤ x then k + 2 else NT
/-- an index with `x ≤ cl`: `θ ≤ arccos x` (also for `x > 1`) -/
@[inline] def idxLo (T : Tab) (x : Nat) : Nat :=
  let k := acosIdx x
  if k ≤ NT && x ≤ T.cl[k]! then k else if x ≤ T.cl[k-1]! && k - 1 ≤ NT then k - 1 else 0

/-- square root rounded down (guess by floating point, checked) -/
@[inline] def isq (n : Nat) : Nat :=
  let g := (Float.sqrt n.toUInt64.toFloat).toUInt64.toNat
  if g * g ≤ n && n < (g + 1) * (g + 1) then g else if (g - 1) * (g - 1) ≤ n && n < g * g then g - 1 else Nat.sqrt n
where
  /-- slow version -/
  Nat.sqrt (n : Nat) : Nat := go n (n.log2 / 2 + 1) 0
  /-- bit by bit -/
  go (n : Nat) : Nat → Nat → Nat
    | 0, a => a
    | b + 1, a => if (a + 2 ^ b) * (a + 2 ^ b) ≤ n then go n b (a + 2 ^ b) else go n b a

/-- `x = X + xr ε + G·η ± Q`, `|xr ε + G·η| ≤ V` (scale `2^-30`), `xr a = ± sl`, `|G| ≤ gb 2^-25` -/
structure Mdl where
  X : Nat
  V : Nat
  Q : Nat
  neg : Bool
  sl : Nat
  gb : Nat
  R : Nat
  iR : Nat
deriving Inhabited

/-- the tangent used for a box: index chosen by floating point; valid if `hi ≤ z`; otherwise the constant `1/2` -/
@[inline] def tanIdx (T : Tab) (X hi : Nat) : Nat :=
  let k0 := acosIdx X
  let k := if hi < 1073741824 then k0 else
    let u := f2_0 * (hi - 1073741824).toUInt64.toFloat / f1073741824_0
    max k0 ((Float.sqrt u * (f1_0 + u / f16_0) * f62582_27770646).ceil.toUInt64.toNat + 1)
  if k < NT && hi ≤ T.z[k]! && 0 < k then k else if k + 1 + k / 256 < NT && hi ≤ T.z[k + 1 + k / 256]! then k + 1 + k / 256 else NT

/-- an upper bound of the mean of `h/π` over a box: value and change -/
@[inline] def upLine (T : Tab) (M : Mdl) (dc : Nat) : Nat × Nat :=
  let k := tanIdx T M.X (M.X + M.V + M.Q)
  if k = NT then (cHalf, 0) else
  let s := T.sg[k]!
  let c := T.cu[k]!
  let c := c + M.Q
  let e := 4 + (s * 5 + 3 * M.sl + s * (M.gb * dc / 1048576 + 1)) / 16384
  ((if M.X ≤ c then k * 65536 + s * (c - M.X) / 16384 + 1 + e else k * 65536 + e - (s - 2) * (M.X - c) / 16384), s * M.sl / 16384)

/-- the chord of arccos on `[lo, hi]`: `(j, slope)`; slope `0` if there is none -/
@[inline] def chord (T : Tab) (lo hi : Nat) : Nat × Nat :=
  let i := idxUp T lo
  let j := idxLo T hi
  if j < i && 0 < j then (j, (i - j) * 1073741824 / (T.cl[j]! + 2 - T.cl[i]!)) else (0, 0)

/-- a lower bound of the mean of `h/π`: value and change, `(0, 0)` if there is none -/
@[inline] def loLine (T : Tab) (M : Mdl) (dc : Nat) : Nat × Nat :=
  if M.X < M.V + M.Q then (0, 0) else
  let c := chord T (M.X - M.V - M.Q) (M.X + M.V + M.Q)
  if c.1 = 0 then (0, 0) else
  let v := c.1 * 65536 + c.2 * (T.cl[c.1]! - (M.X + M.Q)) / 16384
  let d := c.2 * M.sl / 16384
  let e := 3 + c.2 * (M.gb * dc / 1048576 + 2) / 16384
  if v < d + e then (0, 0) else (v - e, d)

/-! ### The table: `C, S` scale `2^64`, every entry the last one turned by `π/(2 NT)` -/
def piN : Nat := 57952155664616982739 -- floor (π 2^64)
def stepT : Nat := piN / 196608
def stepC : Nat := 2 ^ 64 - stepT * stepT / 2 ^ 65 - 1
def stepS : Nat := stepT - stepT * stepT / 2 ^ 64 * stepT / 2 ^ 64 / 6
def unitv : Nat → Array (Nat × Nat) → Array (Nat × Nat)
  | 0, A => A
  | n + 1, A => let v := A.back!; unitv n (A.push ((v.1 * stepC - v.2 * stepS) / 2 ^ 64, (v.2 * stepC + v.1 * stepS) / 2 ^ 64))
def mkTab : Tab :=
  let v := unitv NT #[(2 ^ 64 - 1, 0)]
  let sl := 2 ^ 24 -- error of an entry
  { cl := v.mapIdx fun k p => if k = 0 then 2 ^ 30 else if k = NT then 0 else (p.1 - sl) / 2 ^ 34
    cu := v.mapIdx fun k p => if k = 0 then 2 ^ 30 else if k = NT then 0 else (p.1 + sl) / 2 ^ 34 + 1
    sg := v.mapIdx fun k p => if k = 0 then 0 else 12 * 2 ^ 14 * 2 ^ 128 / (piN * (p.2 - 8 * (k + 1))) + 1
    z := v.mapIdx fun k p => (p.1 + k * stepT * p.2 / 2 ^ 64 - 2 ^ 34) / 2 ^ 34 }


end SigmaFifteen.One
