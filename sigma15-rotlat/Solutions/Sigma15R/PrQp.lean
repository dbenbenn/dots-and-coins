import Solutions.Sigma15R.PrK
/-! # Pairs: cells near a lattice point (program, no Mathlib)

When a partner point `p` is near the lattice point `d` (`q = p - d` small), the disc of `d` (disc 0 after the shift) is given scaled by a factor `s > 0`
(in practice `s = 1/|q|`): `N' = s nsq q`, and the forms of `s q` (from forms `C1`, `C2` of `s q₁`, `s q₂`). The other twelve discs are as in `par`.
A positive factor per disc does not change where a disc cuts (`Pd` is invariant), so the planner can be used unchanged. -/
set_option autoImplicit false
namespace SigmaFifteen.FarR.Pair
open SigmaFifteen.FarR.OneB (I64)
open SigmaFifteen.FarR.OneB.I64
open TM

/-- a scaled near disc: the lattice point `d` (units `2^-26`), and forms of `N' = s nsq q`, `s q₁`, `s q₂` -/
structure Sing where
  d : I64 BB × I64 BB
  N : TM
  C1 : TM
  C2 : TM
instance : Inhabited Sing := ⟨⟨(TM.zz, TM.zz), TM.bad, TM.bad, TM.bad⟩⟩
/-- the same seen from `-p` -/
def Sing.neg (S : Sing) : Sing := ⟨(nw S.d.1, nw S.d.2), S.N, S.C1.neg, S.C2.neg⟩

/-- the index of the disc whose offset is `d` (`99` if none) -/
def zIdx (d : I64 BB × I64 BB) : Nat := Id.run do
  let mut z := 99
  for j in [0:13] do
    let e := offA[j]!
    if e.1.v == d.1.v && e.2.v == d.2.v then z := j
  return z

/-- the scaled disc -/
def scD (S : Sing) : Dsc :=
  let r := toF S.N.c
  ⟨S.C1, S.C2, S.N, Float.atan2 (k1p7320508075688772 * toF S.C2.c) (toF S.C1.c) * 6 / pi', if r < 2 then Float.acos (r / 2) * 6 / pi' else 0,
    false, (S.C1.muli two8, S.C2.muli two8), (S.C1.add (S.C2.muli three), S.C2.sub S.C1), ((S.C2.muli three).sub S.C1, (S.C1.add S.C2).neg)⟩

/-- **the partner near the lattice point `S.d`**: shift by `S.d`, discs of `mkPar`, disc 0 replaced by the scaled one.
Fails unless `S.d` is a lattice vector, `nsq q ≤ 2`, and `N' ≤ 2` -/
def parS (p1 p2 : TM) (sg : Bool) (ZZ : TM) (S : Sing) : Option (Array Dsc) :=
  let q1 := p1.sub (TM.cst S.d.1); let q2 := p2.sub (TM.cst S.d.2)
  let z0 := if sg then zIdx S.d else 99
  let P := mkPar q1 q2 z0 ZZ
  let N0 := nsqT q1 q2
  if latOK S.d.1 S.d.2 && N0.ok && decide (N0.hi.v ≤ 134217728) && S.N.ok && decide (S.N.hi.v ≤ 134217728) && decide (z0 ≠ 0) then some (P.set! 0 (scD S)) else none

/-- a partner: ordinary, or near a lattice point -/
def parG (p1 p2 : TM) (sg : Bool) (ZZ : TM) : Option Sing → Option (Array Dsc)
  | none => par p1 p2 sg ZZ
  | some S => parS p1 p2 sg ZZ S

/-- the result of a cell with possibly scaled discs for `X`, `W` (and `-W`), `Y = X - W` -/
structure CellG (Pf : Array Act → Pos → TM → Prop) (X1 X2 W1 W2 Z : TM) (sX sW sY : Option Sing) (single : Bool) where
  PX : Array Dsc
  PW : Array Dsc
  PM : Array Dsc
  PY : Array Dsc
  hX : parG X1 X2 false Z.sqr sX = some PX
  hW : parG W1 W2 true Z.sqr sW = some PW
  hM : single = false → parG W1.neg W2.neg true Z.sqr (sW.map Sing.neg) = some PM
  hY : single = false → parG (X1.sub W1) (X2.sub W2) false Z.sqr sY = some PY
  a : TM
  b : TM
  c : TM
  ha : Sums Pf PX PW 12 a
  hb : single = false → Sums Pf PY PM 12 b
  hc : single = false → Sums Pf PX PY 12 c
  R : TM
  hR : R = if single then a else (a.add b).add c

/-- **the bound of a cell** with possibly scaled near discs -/
def cellQ (Pf : Array Act → Pos → TM → Prop) (H : ∀ A, Rules A (Pf A)) (h0 : ∀ A, Pf A p0 (TM.cst TM.zz)) (X1 X2 W1 W2 Z : TM) (sX sW sY : Option Sing)
    (single : Bool) (tol : Float) : Option (CellG Pf X1 X2 W1 W2 Z sX sW sY single) :=
  match hX : parG X1 X2 false Z.sqr sX, hW : parG W1 W2 true Z.sqr sW with
  | some PX, some PW =>
    match cornerP Pf H h0 PX PW tol with
    | none => none
    | some ⟨a, ha⟩ =>
      if hs : single = true then some ⟨PX, PW, #[], #[], hX, hW, fun h => (by simp_all), fun h => (by simp_all), a, a, a, ha,
        fun h => (by simp_all), fun h => (by simp_all), a, by rw [if_pos hs]⟩ else
      match hM : parG W1.neg W2.neg true Z.sqr (sW.map Sing.neg), hY : parG (X1.sub W1) (X2.sub W2) false Z.sqr sY with
      | some PM, some PY =>
        match cornerP Pf H h0 PY PM tol, cornerP Pf H h0 PX PY tol with
        | some ⟨b, hb⟩, some ⟨c3, hc⟩ => some ⟨PX, PW, PM, PY, hX, hW, fun _ => hM, fun _ => hY, a, b, c3, ha, fun _ => hb, fun _ => hc, (a.add b).add c3, by rw [if_neg hs]⟩
        | _, _ => none
      | _, _ => none
  | _, _ => none
end SigmaFifteen.FarR.Pair
