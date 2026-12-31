import Solutions.Sigma15.OneMod
/-! # Overlap of two arcs on a box (compiled, no Mathlib) -/
set_option autoImplicit false
namespace SigmaFifteen.One
/-! ### Lenses -/
/-- `z = |cross| / (R R') = Z + lin ± Q`, `|lin| ≤ V`, `|grad| ≤ gb` -/
structure ZM where
  Z : Nat
  V : Nat
  Q : Nat
  gb : Nat
/-- `l' - l = (D1 - 1, 1)·..`: the neighbors `(2,0)`, `(1,1)`, `(-1,1)`; `d1p, d1m, d2`: `δ1 = d1p - d1m`, `δ2 = d2` -/
@[inline] def zmodel (n : Node) (L1 L2 d1p d1m d2 R R' iR iR' : Nat) : ZM :=
  -- cross = l × δ + y1 δ2 ... = (l1 - y1) δ2 - (l2 - y2) δ1
  let p := (L1 * p50) * d2 + (256 * p50 + n.lam * n.wv) * d1p + (L2 * p50) * d1m
  let m := (256 * p50 + n.lam * 33554432) * d2 + (L2 * p50) * d1p + (256 * p50 + n.lam * n.wv) * d1m
  let c := dist p m
  let Z := c * 1859775393 / (R * R')
  let eZ := 4 + 4 * Z / R + 4 * Z / R'
  -- gradient of the cross product on e1 = el (1, w), e2 = (0, f)
  let g := n.el * (dist (d2 * 33554432 + d1m * n.wv) (d1p * n.wv) + 1) / 33554432 + 1 + n.f * (d1p + d1m)
  let rr := (iR + 5) * (iR' + 5) / 33554432 + 1
  let V := (g * 1859775394 / 33554432 + 1) * rr / 33554432 + 1 + ((Z + eZ) * (n.rho * (iR + iR' + 10) / 33554432 + 1) / 33554432 + 1)
  let b := n.rho * (p50 / (R - n.rho) + 1) / 33554432 + 1
  let b' := n.rho * (p50 / (R' - n.rho) + 1) / 33554432 + 1
  let q := (b * b + b' * b' + b * b') / 1048576 + 1
  let Q := (Z + eZ) * q / 1073741824 + 1 + (V * (32 * (b + b') + (b * b' / 1048576 + 1)) / 1073741824 + 1) + eZ
  ⟨Z, V, Q, 4 * rr + 2 * (Z + eZ) * (iR + iR' + 10) / 1073741824 + 1⟩

@[inline] def min3 (a b c : Nat) : Nat := min a (min b c)

/-- what is known about the overlap on a box: `r`: value, sign and change of a lower bound of the mean of twice the measure; `hi`: crude upper bound (table index) -/
structure Lens where
  v : Nat
  neg : Bool
  d : Nat
  hi : Nat
  est : Nat
/-- **the overlap on a box** from the models of the two arcs -/
@[inline] def lens (T : Tab) (n : Node) (L1 L2 d1p d1m d2 N N' R R' : Nat) (M M' : Mdl) : Lens :=
  if R < 16777216 || R' < 16777216 then ⟨0, false, 0, 1, cHalf⟩ else
  let z := zmodel n L1 L2 d1p d1m d2 R R' M.iR M'.iR
  let hu := idxUp T (M.X - M.V - M.Q)
  let hl := idxLo T (M.X + M.V + M.Q)
  let qu := idxUp T (M'.X - M'.V - M'.Q)
  let ql := idxLo T (M'.X + M'.V + M'.Q)
  let zlo := z.Z - z.V - z.Q
  let zhi := z.Z + z.V + z.Q
  let ie := 2 * (n.rho * (R + R' + 4) + n.rho * n.rho) + 8
  let acute := decide (4 * p50 + ie ≤ N + N')
  let obt := decide (N + N' + ie ≤ 4 * p50)
  -- arcsin z in [am, aM]
  let am := NT - idxUp T zlo
  let aM := NT - idxLo T zhi
  let pu := if acute then aM else 2 * NT - am
  let pl := if acute then am else if obt then 2 * NT - aM else am
  let hi := min3 (2 * hu) (2 * qu) (hu + qu - pl)
  if hi = 0 then ⟨0, false, 0, 0, 0⟩ else
  let co := min3 (2 * hl) (2 * ql) (hl + ql - pu) * 65536
  let v := loLine T M n.dc
  let v' := loLine T M' n.dc
  -- (value, neg, change) of an affine lower bound
  let r : Nat × Bool × Nat :=
    if (acute || obt) && hu - ql ≤ pl && qu - hl ≤ pl && v.1 ≠ 0 && v'.1 ≠ 0 && z.V + z.Q ≤ z.Z then
      -- upper bound of φ
      let Mz : Mdl := ⟨z.Z, z.V, z.Q, false, 0, z.gb, 0, 0⟩
      let w : Nat :=
        if obt then cHalf + (upLine T Mz n.dc).1 else
        let c := (loLine T Mz n.dc).1
        if c = 0 then 0 else cHalf - c
      if w = 0 then (0, false, 0) else
      let val := v.1 + v'.1 - w
      let c : Bool × Nat := if M.neg = M'.neg then (M.neg, v.2 + v'.2) else if v.2 ≤ v'.2 then (M'.neg, v'.2 - v.2) else (M.neg, v.2 - v'.2)
      if val ≤ c.2 then (0, false, 0) else (val, c.1, c.2)
    else (0, false, 0)
  let r := if r.1 < co then (co, false, 0) else r
  let est := if r.2.2 = 0 then hi * 65536 else
    let h := acosEst M.X
    let q := acosEst M'.X
    let a := cHalf - acosEst z.Z
    min3 (2 * h) (2 * q) (h + q - (if obt then 2 * cHalf - a else a))
  ⟨r.1, r.2.1, r.2.2, hi, est⟩

end SigmaFifteen.One
