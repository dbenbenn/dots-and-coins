import Solutions.Sigma15.TriKP
/-!
# The pair table T: the program

`T` is the interpolation of `tv` (bilinear on the nodes `Y`, linear between the angles `pi t / 1024`, unit `2^-16`, plus `2 oT`) plus twice a raise,
constant on each of `sp x sp` parts of a pair of cells and on each angle step. No Mathlib here.
-/
set_option autoImplicit false
namespace SigmaFifteen.Sto

/-- the table; `rz` is used for `c' ≤ c`, and for `b ≤ a` if `c' = c` -/
structure Tab where
  /-- nodes, unit `2^-28` -/
  Y : Array Nat
  oT : Nat
  /-- `tv k l t`, `l ≤ k`, `t ≤ 1024` -/
  tv : Nat → Nat → Nat → Nat
  /-- number of parts of the cells `c`, `c'` -/
  sp : Nat → Nat → Nat
  /-- raise for the parts `a`, `b` and the angle step `t`, unit `2^-16`, for `T / 2` -/
  rz : Nat → Nat → Nat → Nat → Nat → Nat
  /-- the largest for the angle steps `t0 ≤ t < t1` -/
  mz : Nat → Nat → Nat → Nat → Nat → Nat → Nat

/-- largest `f a`, .., `k` values -/
def mxx (f : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, z => z
  | k + 1, a, z => mxx f k (a + 1) (max z (f a))
/-- end `e` of a part of a merged cell, not below the first positive node, unit `2^-40` -/
def ptn (X : Array Nat) (i l j e : Nat) : Nat := let a := (j + e) * 2 ^ (12 - l); max (X[i]! * (4096 - a) + X[i + 1]! * a) (X[1]! * 4096)
/-- first and last of the `s` parts of `[y, y + w]` that are needed for `[lo, hi]` -/
def parts (y w s lo hi : Nat) : Nat × Nat :=
  let a0 := min (s - 1) ((lo - y) * s / w)
  (a0, max a0 (min (s - 1) (((hi - y) * s + (w - 1)) / w - 1)))
def Tab.mzs (Q : Tab) (c c' a b t0 t1 : Nat) : Nat := if c = c' && Nat.blt a b then Q.mz c c' b a t0 t1 else Q.mz c c' a b t0 t1
/-- the raise for parts of merged cells; `lT` is the cell of `Y` of a merged cell -/
def Tab.raise (Q : Tab) (X lT : Array Nat) (i l j i' l' j' t0 t1 : Nat) : Nat :=
  let c := lT[i]!; let c' := lT[i']!; let s := Q.sp c c'
  if s ≤ 1 then Q.mz c c' 0 0 t0 t1 else
  let (a0, a1) := parts (Q.Y[c]! * 4096) ((Q.Y[c + 1]! - Q.Y[c]!) * 4096) s (ptn X i l j 0) (ptn X i l j 1)
  let (b0, b1) := parts (Q.Y[c']! * 4096) ((Q.Y[c' + 1]! - Q.Y[c']!) * 4096) s (ptn X i' l' j' 0) (ptn X i' l' j' 1)
  mxx (fun a => mxx (fun b => Q.mzs c c' a b t0 t1) (b1 + 1 - b0) b0 0) (a1 + 1 - a0) a0 0
end SigmaFifteen.Sto
