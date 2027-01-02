import Solutions.Sigma15R.PrI
/-! # Pairs: discs of the partners, charts, the bound of the three corners on a cell (program, no Mathlib)

A partner `X` (affine forms of its PQ coordinates on the cube) has the seven discs `X + off j`. Chart `k < 6`: `g = rotL^[k]`, chart `6 + k`: `refL ∘ rotL^[k]`;
`a = 2 (g c).1`, `b = 2 (g c).2`. A disc is left out, or marked as not cutting, only after an integer test that it does not cut for any `u` in `[0, 1]`. -/
set_option autoImplicit false
namespace SigmaFifteen.FarR.Pair
open SigmaFifteen.FarR.OneB (I64)
open SigmaFifteen.FarR.OneB.I64
open TM

/-! constants (a literal inside a function is converted at every call) -/
def k1e9 : Float := 1e9
def k3p8 : Float := 3.8
def k1em9 : Float := 1e-9
def k1p7320508075688772 : Float := 1.7320508075688772
/-- the offsets `off j` (the lattice points with `nsq ≤ 12`), units `2^-26` -/
def offA : Array (I64 BB × I64 BB) := #[(⟨0, by decide⟩, ⟨0, by decide⟩), (⟨134217728, by decide⟩, ⟨0, by decide⟩), (⟨-134217728, by decide⟩, ⟨0, by decide⟩),
  (⟨67108864, by decide⟩, ⟨67108864, by decide⟩), (⟨-67108864, by decide⟩, ⟨67108864, by decide⟩), (⟨67108864, by decide⟩, ⟨-67108864, by decide⟩), (⟨-67108864, by decide⟩, ⟨-67108864, by decide⟩),
  (⟨201326592, by decide⟩, ⟨67108864, by decide⟩), (⟨201326592, by decide⟩, ⟨-67108864, by decide⟩), (⟨-201326592, by decide⟩, ⟨67108864, by decide⟩),
  (⟨-201326592, by decide⟩, ⟨-67108864, by decide⟩), (⟨0, by decide⟩, ⟨134217728, by decide⟩), (⟨0, by decide⟩, ⟨-134217728, by decide⟩)]
instance : Inhabited (I64 BB × I64 BB) := ⟨(TM.zz, TM.zz)⟩
structure Dsc where
  q1 : TM
  q2 : TM
  N : TM
  /-- hints: angle of the center and half angle of the cut, units 30 degrees -/
  ph : Float
  th : Float
  /-- `N ≥ 4` on the cube: never cuts -/
  far : Bool
  /-- the forms `(a, b)` of the charts 0, 1, 2 -/
  f0 : TM × TM
  f1 : TM × TM
  f2 : TM × TM
instance : Inhabited Dsc := ⟨⟨TM.bad, TM.bad, TM.bad, 0, 0, false, (TM.bad, TM.bad), (TM.bad, TM.bad), (TM.bad, TM.bad)⟩⟩
def three : I64 8 := ⟨3, by decide⟩
def two8 : I64 8 := ⟨2, by decide⟩
/-- `nsq` -/
@[inline] def nsqT (q1 q2 : TM) : TM := q1.sqr.add (q2.sqr.muli three)
def pi' : Float := 3.141592653589793
/-- `nsq ≥ 4` on the cube: by `N`, or by one coordinate -/
def farT (N q1 q2 : TM) : Bool := (N.ok && decide (268435456 ≤ N.lo.v)) ||
  (q1.ok && (decide (134217728 ≤ q1.lo.v) || decide (q1.hi.v ≤ -134217728))) || (q2.ok && (decide (77490642 ≤ q2.lo.v) || decide (q2.hi.v ≤ -77490642)))
/-- the discs of a partner; `N0` replaces `nsq` of the disc `z0` -/
def mkPar (p1 p2 : TM) (z0 : Nat) (N0 : TM) : Array Dsc := Id.run do
  let mut o := #[]
  for j in [0:13] do
    let e := offA[j]!
    let q1 := p1.addc e.1; let q2 := p2.addc e.2
    let N := if j == z0 then N0 else nsqT q1 q2
    let r := Float.sqrt (toF N.c)
    o := o.push ⟨q1, q2, N, Float.atan2 (k1p7320508075688772 * toF q2.c) (toF q1.c) * 6 / pi', if r < 2 then Float.acos (r / 2) * 6 / pi' else 0,
      farT N q1 q2, (q1.muli two8, q2.muli two8), (q1.add (q2.muli three), q2.sub q1), ((q2.muli three).sub q1, (q1.add q2).neg)⟩
  return o
/-- the forms of a chart -/
def forms (e : Dsc) (k : Nat) : TM × TM :=
  let i := k % 3
  let sa := k % 6 < 3
  let sb := if k < 6 then sa else !sa
  let (a, b) := if i == 0 then e.f0 else if i == 1 then e.f1 else e.f2
  (if sa then a else a.neg, if sb then b else b.neg)
/-- the disc does not cut at any `u` in `[0, 1]`, by the line of `ρ` at `v` -/
def goodAll (N a b : TM) (v : Float) : Bool :=
  let i := 1 / Float.sqrt (1 + v * v / 3)
  let K1 := ps ((i * fS).toInt64 - 1)
  let K2 := ps (i * v * fS / 3).toInt64
  let f := (TM.mulk 26 N (K1.wk 2147483648)).sub a
  let g := f.add ((TM.mulk 26 N (K2.wk 2147483648)).sub b)
  lineOK K1 K2 && f.ok && g.ok && decide (0 ≤ f.lo.v) && decide (0 ≤ g.lo.v)
/-- the same with intervals only (no affine forms): `K1 N - a ≥ 0` and `(K1 + K2) N - a - b ≥ 0` on the cube -/
@[inline] def goodI (N a b : TM) (K1 K2 : Pos) : Bool :=
  lineOK K1 K2 && N.ok && a.ok && b.ok && decide (((a.hi.mul TM.S1).v ≤ (K1.mul N.lo).v)) && decide ((((a.hi.add b.hi).mul TM.S1).v ≤ ((K1.add K2).mul N.lo).v))
/-- `1/ρ(1/2)` and `(1/2)/(3 ρ(1/2))`, rounded down -/
def K1h : Pos := ⟨64476110, by decide⟩
def K2h : Pos := ⟨10746018, by decide⟩
/-- never cuts -/
def never (N a b : TM) : Bool :=
  (N.ok && decide (268435456 ≤ N.lo.v)) || (a.ok && b.ok && decide (a.hi.v ≤ 0) && decide ((a.hi.add b.hi).v ≤ 0)) || goodI N a b K1h K2h ||
    (toF N.c > k3p8 && (let ac := toF a.c; let bc := toF b.c; let v := if ac > 0 then (let t := 3 * bc / ac; if t < 0 then 0 else if t > 1 then 1 else t) else if bc > 0 then 1 else 0
     goodAll N a b v))
def ang2u (x : Float) : Float := if x ≤ 0 then -k1em9 else if x ≥ 1 then 1 + k1em9 else k1p7320508075688772 * Float.tan (x * pi' / 6)
/-- the disc in chart `k`, if it matters -/
def actOf (e : Dsc) (k pt : Nat) : Option Act :=
  if e.far && !e.N.ok then none else
  let (a, b) := forms e k
  let ac := toF a.c; let bc := toF b.c
  let nv := e.far || never e.N a b
  if nv && toF e.N.c > k1p03 * (if bc > 0 then ac + bc else ac) then none else
  let ph := if k < 6 then e.ph - 2 * k.toFloat else -(e.ph - 2 * (k - 6).toFloat)
  let ph := if ph > 7 then ph - 12 else if ph < -5 then ph + 12 else ph
  let l := ph - e.th; let h := ph + e.th
  let (lo, hi) := if nv then (-2, -2) else if h ≤ 0 then (-1, -1) else if l ≥ 1 then (2, 2) else (if l ≤ 0 then -1 else ang2u l, if h ≥ 1 then 2 else ang2u h)
  some ⟨e.N, a, b, !nv, pt, lo, hi, toF e.N.c, ac, bc⟩
/-- the discs of chart `k` of both partners -/
def acts (X Y : Array Dsc) (k : Nat) : Array Act :=
  ((X.filterMap fun e => actOf e k 0) ++ Y.filterMap fun e => actOf e k 1)

/-- the planner without a proof (for runs that test it) -/
theorem rulesT (A : Array Act) : Rules A (fun _ _ => True) := ⟨fun _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩
def chartT (X Y : Array Dsc) (k : Nat) (tol : Float) : Option TM :=
  let A := acts X Y k
  (chart (P := fun _ _ => True) (rulesT A) trivial tol).map (·.1)

/-- a shift by a lattice vector `(2i+j, j)` (units `2^-26`) so that the center is nearest to 0 -/
def red (p1 p2 : TM) : I64 BB × I64 BB := Id.run do
  let x := toF p1.c; let y := toF p2.c
  let yy := Float.round y
  let mut best : I64 BB × I64 BB := (TM.zz, TM.zz); let mut m := k1e9
  for jj in [0:3] do
    let j := yy - 1 + jj.toFloat
    let X := x - j
    let i := Float.round (X / 2)
    let X := X - 2 * i
    let Y := y - j
    let N := X * X + 3 * Y * Y
    if N < m then
      m := N
      best := (cl30 ((2 * i + j) * fS).toInt64, cl30 (j * fS).toInt64)
  return best
/-- the shift is a lattice vector -/
def latOK (d1 d2 : I64 BB) : Bool := d1.v % 67108864 == 0 && d2.v % 67108864 == 0 && (d1.v - d2.v) % 134217728 == 0
/-- the partner; for `w` (`sg`) the disc of `w` itself gets `N = Z²`. Fails unless the shift is a lattice vector and `nsq ≤ 2` for the shifted point -/
def par (p1 p2 : TM) (sg : Bool) (ZZ : TM) : Option (Array Dsc) :=
  let d := red p1 p2
  let q1 := p1.sub (TM.cst d.1); let q2 := p2.sub (TM.cst d.2)
  let z0 := if sg then Id.run do
      let mut z := 99
      for j in [0:13] do
        let e := offA[j]!
        if e.1.v == d.1.v && e.2.v == d.2.v then z := j
      return z
    else 99
  let P := mkPar q1 q2 z0 ZZ
  let N0 := nsqT q1 q2
  if latOK d.1 d.2 && N0.ok && decide (N0.hi.v ≤ 134217728) then some P else none
/-- the sum over the twelve charts of a corner -/
def cornerT (X Y : Array Dsc) (tol : Float) : Option TM := Id.run do
  let mut R := TM.cst TM.zz
  for k in [0:12] do
    match chartT X Y k tol with
    | none => return none
    | some r => R := R.add r
  return some R
/-- three corners (`single`: one) -/
def cellT (X1 X2 W1 W2 Z : TM) (single : Bool) (tol : Float) : Option TM :=
  let ZZ := Z.sqr
  match par X1 X2 false ZZ, par W1 W2 true ZZ with
  | some PX, some PW =>
    if single then cornerT PX PW tol else
    match par W1.neg W2.neg true ZZ, par (X1.sub W1) (X2.sub W2) false ZZ with
    | some PM, some PY =>
      match cornerT PX PW tol, cornerT PY PM tol, cornerT PX PY tol with
      | some a, some b, some d => some ((a.add b).add d)
      | _, _, _ => none
    | _, _ => none
  | _, _ => none

/-! ### Cells from floating point numbers (tests only) -/
def tmF (c l0 l1 l2 l3 r : Float) : TM :=
  mk6 true (ofF c) (ofF l0) (ofF l1) (ofF l2) (ofF l3) ((ofF r).add (⟨4, by decide⟩ : I64 4))
/-- the cell of `C/cell8.h` (`Hcell8`): true coordinates `x, y`, angle `a`, `z`, half widths -/
def cellF (x y a z hx hy ha hz : Float) (single : Bool) (tol : Float) : Option TM :=
  let s3 := k1p7320508075688772
  let c := Float.cos a; let s := Float.sin a
  let rho := k0p5 * (z + hz) * ha * ha + ha * hz
  cellT (tmF x hx 0 0 0 0) (tmF (y / s3) 0 (hy / s3) 0 0 0) (tmF (z * c) 0 0 (-z * s * ha) (c * hz) rho) (tmF (z * s / s3) 0 0 (z * c * ha / s3) (s * hz / s3) (rho / s3))
    (tmF z 0 0 0 hz 0) single tol
end SigmaFifteen.FarR.Pair

/-! ### With an invariant (the proof is carried along; `PrM` gives the invariant) -/
namespace SigmaFifteen.FarR.Pair
/-- `R` is the sum of results of the charts `0 … n-1` of the partners `X`, `Y` -/
inductive Sums (Pf : Array Act → Pos → TM → Prop) (X Y : Array Dsc) : Nat → TM → Prop
  | zero : Sums Pf X Y 0 (TM.cst TM.zz)
  | succ {n : Nat} {R r : TM} : Sums Pf X Y n R → Pf (acts X Y n) p1 r → Sums Pf X Y (n + 1) (R.add r)
/-- the twelve charts of a corner -/
def cornerP (Pf : Array Act → Pos → TM → Prop) (H : ∀ A, Rules A (Pf A)) (h0 : ∀ A, Pf A p0 (TM.cst TM.zz)) (X Y : Array Dsc) (tol : Float) :
    Option {R : TM // Sums Pf X Y 12 R} :=
  let rec go (n : Nat) (R : TM) (h : Sums Pf X Y n R) (f : Nat) : Option {R : TM // Sums Pf X Y 12 R} :=
    if hn : n = 12 then some ⟨R, hn ▸ h⟩ else
    match f with
    | 0 => none
    | f + 1 =>
      match chart (H (acts X Y n)) (h0 (acts X Y n)) tol with
      | none => none
      | some ⟨r, hr⟩ => go (n + 1) (R.add r) (Sums.succ h hr) f
  go 0 (TM.cst TM.zz) Sums.zero 12
/-- the result of a cell: the partners and the sums of their corners -/
structure CellR (Pf : Array Act → Pos → TM → Prop) (X1 X2 W1 W2 Z : TM) (single : Bool) where
  PX : Array Dsc
  PW : Array Dsc
  PM : Array Dsc
  PY : Array Dsc
  hX : par X1 X2 false Z.sqr = some PX
  hW : par W1 W2 true Z.sqr = some PW
  hM : single = false → par W1.neg W2.neg true Z.sqr = some PM
  hY : single = false → par (X1.sub W1) (X2.sub W2) false Z.sqr = some PY
  a : TM
  b : TM
  c : TM
  ha : Sums Pf PX PW 12 a
  hb : single = false → Sums Pf PY PM 12 b
  hc : single = false → Sums Pf PX PY 12 c
  R : TM
  hR : R = if single then a else (a.add b).add c
/-- **the bound of a cell** (three corners, or one if `single`) -/
def cellP (Pf : Array Act → Pos → TM → Prop) (H : ∀ A, Rules A (Pf A)) (h0 : ∀ A, Pf A p0 (TM.cst TM.zz)) (X1 X2 W1 W2 Z : TM) (single : Bool) (tol : Float) :
    Option (CellR Pf X1 X2 W1 W2 Z single) :=
  match hX : par X1 X2 false Z.sqr, hW : par W1 W2 true Z.sqr with
  | some PX, some PW =>
    match cornerP Pf H h0 PX PW tol with
    | none => none
    | some ⟨a, ha⟩ =>
      if hs : single = true then some ⟨PX, PW, #[], #[], hX, hW, fun h => (by simp_all), fun h => (by simp_all), a, a, a, ha,
        fun h => (by simp_all), fun h => (by simp_all), a, by rw [if_pos hs]⟩ else
      match hM : par W1.neg W2.neg true Z.sqr, hY : par (X1.sub W1) (X2.sub W2) false Z.sqr with
      | some PM, some PY =>
        match cornerP Pf H h0 PY PM tol, cornerP Pf H h0 PX PY tol with
        | some ⟨b, hb⟩, some ⟨c, hc⟩ => some ⟨PX, PW, PM, PY, hX, hW, fun _ => hM, fun _ => hY, a, b, c, ha, fun _ => hb, fun _ => hc, (a.add b).add c, by rw [if_neg hs]⟩
        | _, _ => none
      | _, _ => none
  | _, _ => none
end SigmaFifteen.FarR.Pair
