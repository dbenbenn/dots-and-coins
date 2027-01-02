import Solutions.Sigma15R.OneBd
/-! # One far partner: bounds of the two functions on a box (program, no Mathlib)

Positions `(x₁, x₂)` in units `2^-16`, directions `t = j / 3072`, `j ≤ 1024`, `v = (1, t)` turned: `v₁` and `3 v₂` in units `2^-11`.
Bounds are given by values at the four corners `(lo,lo), (hi,lo), (lo,hi), (hi,hi)`: the function is at most the bilinear interpolation.
Floating point numbers are used for hints only. -/
set_option autoImplicit false
namespace SigmaFifteen.FarR.OneB
open I64

/-! ## Constants of an interval of directions -/
def cdv (a b : Int) : Int := a / b + 1

structure Nd where
  j0 : I64 1024
  j1 : I64 1024
  /-- length `2^f` -/
  pw : I64 1024
  /-- `√w` at the ends, from above, `2^-20` -/
  r0 : I64 2097152
  r1 : I64 2097152
  /-- ends of a linear function above `min (b w⁻¹) 1`, `b = 1 + 2/36`, `1 + 3/36`; `2^-45` -/
  e10 : I64 52776558133248
  e11 : I64 52776558133248
  e20 : I64 52776558133248
  e21 : I64 52776558133248
  /-- below `w⁻¹` at the ends -/
  q0 : I64 52776558133248
  q1 : I64 52776558133248
  /-- ends of a linear function above `w⁻¹` -/
  t0 : I64 52776558133248
  t1 : I64 52776558133248
  /-- ends of a function above `- ∑ Λ h`, `2^-24` -/
  g0 : I64 70368744177664
  g1 : I64 70368744177664
  /-- below `b w⁻¹` at the ends, `b = 1, 1 + 1/36, 1 + 2/36`, `2^-40` -/
  b00 : I64 2199023255552
  b01 : I64 2199023255552
  b10 : I64 2199023255552
  b11 : I64 2199023255552
  b20 : I64 2199023255552
  b21 : I64 2199023255552
  /-- `e2` in units `2^-40` -/
  f0 : I64 2199023255552
  f1 : I64 2199023255552
  /-- hints -/
  cr : Float

def QQ : Int := 3145728
def PP (j : Int) : Int := QQ + j * j
/-- numerator (over `Pm²`) of the tangent of `w⁻¹` at the middle, at an end -/
def tn (jj d s : Int) : Int := 4 * QQ * (4 * QQ + jj * jj) + s * (8 * jj * QQ * d)
def eN (jj d s b : Int) : Int := let Pm := 4 * QQ + jj * jj
  if 36 * Pm ≤ b * (4 * QQ) then 35184372088832 else cdv (b * tn jj d s * 35184372088832) (36 * (Pm * Pm))
def gz (jj d s j b : Int) : Int := let Pm := 4 * QQ + jj * jj
  cdv (b * tn jj d s * 35184372088832) (36 * (Pm * Pm)) - min ((b + 1) * QQ * 35184372088832 / (36 * PP j)) 35184372088832
/-- the two values of one band; nothing if that is better -/
def gp (jj d j0 j1 b : Int) : Int × Int := let a := gz jj d 1 j0 b; let c := gz jj d (-1) j1 b; if a + c < 0 then (a, c) else (0, 0)
def rN (j : Int) : Int := (Nat.sqrt (1099511627776 * PP j / QQ).toNat : Int) + 1
def flt (x : Int) : Float := Float.ofInt x

def mkNd (f i : Nat) : Option Nd := do
  let d : Int := 2 ^ f
  let j0 : Int := i * d; let j1 := j0 + d; let jj := j0 + j1; let Pm := 4 * QQ + jj * jj
  let T := fun s => cdv (tn jj d s * 35184372088832) (Pm * Pm)
  let g := gp jj d j0 j1 36; let g' := gp jj d j0 j1 37; let g'' := gp jj d j0 j1 38
  let bb := fun b j => b * QQ * 1099511627776 / (36 * PP j)
  let tm := flt jj / 6144; let len := flt d / 3072; let KL := 8660.254 * len
  let kk := fun (b : Float) (k : Float) => if 1 + 3 * (flt j0 / 3072) * (flt j0 / 3072) < b && b < 1 + 3 * (flt j1 / 3072) * (flt j1 / 3072) then k * 1.5 * tm * len else 0
  let j0' ← ofI? 1024 (by decide) j0
  let j1' ← ofI? 1024 (by decide) j1
  let pw ← ofI? 1024 (by decide) d
  let r0 ← ofI? 2097152 (by decide) (rN j0)
  let r1 ← ofI? 2097152 (by decide) (rN j1)
  let e10 ← ofI? 52776558133248 (by decide) (eN jj d 1 38)
  let e11 ← ofI? 52776558133248 (by decide) (eN jj d (-1) 38)
  let e20 ← ofI? 52776558133248 (by decide) (eN jj d 1 39)
  let e21 ← ofI? 52776558133248 (by decide) (eN jj d (-1) 39)
  let q0 ← ofI? 52776558133248 (by decide) (QQ * 35184372088832 / PP j0)
  let q1 ← ofI? 52776558133248 (by decide) (QQ * 35184372088832 / PP j1)
  let t0 ← ofI? 52776558133248 (by decide) (T 1)
  let t1 ← ofI? 52776558133248 (by decide) (T (-1))
  let g0 ← ofI? 70368744177664 (by decide) (cdv (344 * g.1 + 6932 * g'.1 + 142922 * g''.1) 2097152)
  let g1 ← ofI? 70368744177664 (by decide) (cdv (344 * g.2 + 6932 * g'.2 + 142922 * g''.2) 2097152)
  let b00 ← ofI? 2199023255552 (by decide) (bb 36 j0)
  let b01 ← ofI? 2199023255552 (by decide) (bb 36 j1)
  let b10 ← ofI? 2199023255552 (by decide) (bb 37 j0)
  let b11 ← ofI? 2199023255552 (by decide) (bb 37 j1)
  let b20 ← ofI? 2199023255552 (by decide) (bb 38 j0)
  let b21 ← ofI? 2199023255552 (by decide) (bb 38 j1)
  let f0 ← ofI? 2199023255552 (by decide) (cdv (eN jj d 1 39) 32)
  let f1 ← ofI? 2199023255552 (by decide) (cdv (eN jj d (-1) 39) 32)
  return ⟨j0', j1', pw, r0, r1, e10, e11, e20, e21, q0, q1, t0, t1, g0, g1, b00, b01, b10, b11, b20, b21, f0, f1, KL * (0.14336 * 0.5 * len * len + kk (38 / 36) 0.010484 + kk (39 / 36) 0.14336)⟩

/-- all intervals; the interval `i` of length `2^f` at `2^(10-f) + i` -/
def mkTab : Array (Option Nd) := Array.ofFn (n := 2048) fun n => if n.1 = 0 then none else let lev := Nat.log2 n.1; mkNd (10 - lev) (n.1 - 2 ^ lev)

/-! ## Numbers for the hints -/
@[noinline] def h0 : Float := 7.62939453125e-6
@[noinline] def h1 : Float := 7.450580596923828e-9
@[noinline] def h2 : Float := 0.5
@[noinline] def h3 : Float := 0.7
@[noinline] def h4 : Float := 1e-7
@[noinline] def h5 : Float := 1.02
@[noinline] def h6 : Float := 8e-6
@[noinline] def h7 : Float := 2.8867513
@[noinline] def h8 : Float := 0.14336
@[noinline] def h9 : Float := 0.3
@[noinline] def h10 : Float := 0.1
@[noinline] def h11 : Float := 0.24

@[noinline] def SCL : Float := 17320.508 / 156 * 5.551115123125783e-17

/-! ## Boxes, partners -/
structure Bx where
  x0 : I64 65536
  x1 : I64 65536
  y0 : I64 32768
  y1 : I64 32768

/-- the seven lattice vectors, `2^16` -/
@[inline] def offX (j : Nat) : I64 131072 := match j with
  | 0 => c 0 _ | 1 => c 131072 _ | 2 => c (-131072) _ | 3 => c 65536 _ | 4 => c (-65536) _ | 5 => c 65536 _ | _ => c (-65536) _
@[inline] def offY (j : Nat) : I64 65536 := match j with
  | 0 => c 0 _ | 1 => c 0 _ | 2 => c 0 _ | 3 => c 65536 _ | 4 => c 65536 _ | 5 => c (-65536) _ | _ => c (-65536) _

/-- directions: `v₁ = (A₁ + B₁ j)`, `3 v₂ = A₂ + B₂ j`, units `2^-11` -/
structure Fr where
  A1 : I64 3072
  B1 : I64 2
  A2 : I64 3072
  B2 : I64 2
def frs : Array Fr := #[⟨c 2048 _, c 0 _, c 0 _, c 2 _⟩, ⟨c 1024 _, c (-1) _, c 3072 _, c 1 _⟩, ⟨c (-1024) _, c (-1) _, c 3072 _, c (-1) _⟩,
  ⟨c (-2048) _, c 0 _, c 0 _, c (-2) _⟩, ⟨c (-1024) _, c 1 _, c (-3072) _, c (-1) _⟩, ⟨c 1024 _, c 1 _, c (-3072) _, c 1 _⟩,
  ⟨c 2048 _, c 0 _, c 0 _, c (-2) _⟩, ⟨c 1024 _, c 1 _, c 3072 _, c (-1) _⟩, ⟨c (-1024) _, c 1 _, c 3072 _, c 1 _⟩,
  ⟨c (-2048) _, c 0 _, c 0 _, c 2 _⟩, ⟨c (-1024) _, c (-1) _, c (-3072) _, c 1 _⟩, ⟨c 1024 _, c (-1) _, c (-3072) _, c (-1) _⟩]

@[inline] def vat (A : I64 3072) (B : I64 2) (j : I64 1024) : I64 5120 := add A (mul B j)

/-- `- 2^45`, `2^47` -/
@[noinline] def lo45 : I64 35184372088832 := c (-35184372088832) _
@[noinline] def hi47 : I64 140737488355328 := c 140737488355328 _
@[noinline] def lo47 : I64 140737488355328 := c (-140737488355328) _
/-- `- 2^47` with the bound of a scaled lower bound -/
@[noinline] def lo47' : I64 (64 * 2199023255552) := c (-140737488355328) _
@[noinline] def hi47' : I64 (64 * 2199023255552) := c 140737488355328 _
/-- values at the corners -/
structure R4 where
  va : I64 1152921504606846976
  vb : I64 1152921504606846976
  vc : I64 1152921504606846976
  vd : I64 1152921504606846976
@[inline] def add? (x y : I64 1152921504606846976) : Option (I64 1152921504606846976) := cut? 1152921504606846976 (x.v + y.v) (-1152921504606846976) 1152921504606846976
def R4.add (x y : R4) : Option R4 := do
  let a ← add? x.va y.va; let b ← add? x.vb y.vb; let c ← add? x.vc y.vc; let d ← add? x.vd y.vd
  return ⟨a, b, c, d⟩
def R4.zero : R4 := ⟨c 0 _, c 0 _, c 0 _, c 0 _⟩

/-- state of the loop over the partners: minima of the lower bounds of `σ` at the corners, ends `0` and `1` -/
structure St where
  a0 : I64 140737488355328
  b0 : I64 140737488355328
  c0 : I64 140737488355328
  d0 : I64 140737488355328
  a1 : I64 140737488355328
  b1 : I64 140737488355328
  c1 : I64 140737488355328
  d1 : I64 140737488355328
  /-- partners that remain, partners with unknown `M` -/
  ms : UInt8
  un : UInt8
  /-- no lower bounds -/
  poor : Bool
  /-- hint -/
  sc : Float
def St.init : St := ⟨c 140737488355328 _, c 140737488355328 _, c 140737488355328 _, c 140737488355328 _, c 140737488355328 _, c 140737488355328 _, c 140737488355328 _, c 140737488355328 _, 0, 0, false, 0⟩

/-- lower bound at a corner: `C₁ M₁ + C₂ M₂ - 32 R²` -/
@[inline] def lw (p q : I64 2486616182048784384) (r : I64 35184372088832) : I64 (2486616182048784384 + 2486616182048784384 + 35184372088832) := sub (add p q) r
/-- minimum with a lower bound, which is known to be at least `- 2^45` -/
@[inline] def mnw {b : Nat} (m : I64 140737488355328) (x : I64 b) : I64 140737488355328 := if le m x then m else if h : lo47.v ≤ x.v ∧ x.v ≤ hi47.v then ⟨x.v, by
    have a := Int64.le_iff_toInt_le.1 h.1; have b := Int64.le_iff_toInt_le.1 h.2
    have e : lo47.v.toInt = -140737488355328 := by decide
    have e' : hi47.v.toInt = 140737488355328 := by decide
    omega⟩ else lo47
@[inline] def I64.fl {a : Nat} (x : I64 a) : Float := x.v.toFloat

/-! ### One partner, in small pieces -/
/-- the type of the lower bounds -/
abbrev Lt := I64 (2486616182048784384 + 2486616182048784384 + 35184372088832)
/-- eight values at the vertices: corners `a b c d` at the ends `0`, `1` -/
structure Q8 (β : Type) where
  a0 : β
  b0 : β
  c0 : β
  d0 : β
  a1 : β
  b1 : β
  c1 : β
  d1 : β
/-- a function of the vertex at all eight vertices -/
@[inline] def map8 {X Y β : Type} (f : X → Y → I64 5120 → I64 5120 → β) (x0 x1 : X) (y0 y1 : Y) (V1 V2 U1 U2 : I64 5120) : Q8 β :=
  ⟨f x0 y0 V1 V2, f x1 y0 V1 V2, f x0 y1 V1 V2, f x1 y1 V1 V2, f x0 y0 U1 U2, f x1 y0 U1 U2, f x0 y1 U1 U2, f x1 y1 U1 U2⟩
/-- a test at all eight vertices, with a value for each end -/
@[inline] def Q8.all {β γ : Type} (p : β → γ → Bool) (q : Q8 β) (e0 e1 : γ) : Bool :=
  p q.a0 e0 && p q.b0 e0 && p q.c0 e0 && p q.d0 e0 && p q.a1 e1 && p q.b1 e1 && p q.c1 e1 && p q.d1 e1
/-- `2 (v, c)` at a vertex, units `2^-27` -/
@[inline] def aV (A B : I64 5120) (x : I64 196608) (y : I64 98304) : I64 (5120 * 196608 + 5120 * 98304) := add (mul A x) (mul B y)
/-- `|c|²` at a vertex, units `2^-32` -/
@[inline] def nV (x : I64 196608) (y : I64 98304) : I64 (196608 * 196608 + 3 * (98304 * 98304)) := add (mul x x) (mul (c 3 3) (mul y y))
/-- `(v, c) ≤ 0` at the vertex -/
@[inline] def negV (x : I64 196608) (y : I64 98304) (A B : I64 5120) : Bool := le (aV A B x y) (c 0 0)
/-- `r₁ |c|² < 2 (v, c)` at the vertex -/
@[inline] def m0V (r : I64 2097152) (x : I64 196608) (y : I64 98304) (A B : I64 5120) : Bool := lt (mul r (nV x y)) (mul (c 67108864 67108864) (aV A B x y))
/-- hints: `px, py, A, s̄`, and the spread of `(v, c)` -/
def hintP (V1 V2 U1 U2 : I64 5120) (x0 x1 : I64 196608) (y0 y1 : I64 98304) : Float × Float × Float × Float × Float :=
  let a0 := aV V1 V2 x0 y0; let d0 := aV V1 V2 x1 y1; let a1 := aV U1 U2 x0 y0; let d1 := aV U1 U2 x1 y1
  let px := (x0.fl + x1.fl) * h0; let py := (y0.fl + y1.fl) * h0; let N := px * px + 3 * py * py
  let A0 := (a0.fl + d0.fl) * h1; let A1 := (a1.fl + d1.fl) * h1; let am := (A0 + A1) * h2
  let big := decide (N ≤ am)
  let sb := if big then N / am else 1
  let A := if big then am * am / N else if am < h3 * N then h3 * N else am
  (px, py, A, sb, (A1 - A0).abs / am)
/-- the vector `y`, `W`, `s̄` of the lower bound (units `2^-15`, `2^-15 / 3`, `2^-20`, `2^-20`), tested -/
def prmS (px py A sb : Float) : Option (I64 1610612 × I64 1610612 × I64 2147483648 × I64 1048576) :=
  let Y1 := cut 1610612 (px / A * 32768).toInt64 (-1610612) 1610612; let Y2 := cut 1610612 (py / A * 98304).toInt64 (-1610612) 1610612
  let R := cut 1048576 (sb * 1048576).toInt64 (-1048576) 1048576
  let y := add (mul (c 3 3) (mul Y1 Y1)) (mul Y2 Y2)
  let W := cut 2147483648 ((mul (c 1024 1024) y).v / (mul (c 3 3) R).v + 1) (-2147483648) 2147483648
  if le (c 1 1) R && le (mul (c 1024 1024) y) (mul (mul (c 3 3) W) R) then some (Y1, Y2, W, R) else none
/-- the lower bound at a vertex, units `2^-45` -/
@[inline] def LS (Y1 Y2 : I64 1610612) (W : I64 2147483648) (R : I64 1048576) (x : I64 196608) (y : I64 98304) (A B : I64 5120) : Lt :=
  lw (wk (mul x (sub (mul (c 65536 65536) Y1) (mul A W))) 2486616182048784384) (wk (mul y (sub (mul (c 65536 65536) Y2) (mul B W))) 2486616182048784384) (mul (c 32 32) (mul R R))
/-- the same for the partner `0` near the lattice point (units `2^-12`, `2^-12 / 3`, `2^-14`, `2^-19`) -/
def prmT (px py A sb : Float) : Option (I64 2097152 × I64 2097152 × I64 34359738368 × I64 524288) :=
  let Y1 := cut 2097152 (px / A * 4096).toInt64 (-2097152) 2097152; let Y2 := cut 2097152 (py / A * 12288).toInt64 (-2097152) 2097152
  let R := cut 524288 (sb * 524288).toInt64 (-524288) 524288
  let y := add (mul (c 3 3) (mul Y1 Y1)) (mul Y2 Y2)
  let W := cut 34359738368 ((mul (c 512 512) y).v / (mul (c 3 3) R).v + 1) (-34359738368) 34359738368
  if le (c 1 1) R && le (mul (c 512 512) y) (mul (mul (c 3 3) W) R) then some (Y1, Y2, W, R) else none
/-- a value in units `2^-39` to units `2^-45`: kept if small, `2^47` if large (a smaller lower bound), `- 2^47` if very negative -/
@[inline] def up64 (z : I64 (8192 * (8192 * 2097152 + 5120 * 34359738368) + 8192 * (8192 * 2097152 + 5120 * 34359738368) + 2 * (524288 * 524288))) : Lt :=
  match cut? 2199023255552 z.v (-2199023255552) 2199023255552 with
  | some z => wk (mul (c 64 64) z) _
  | none => if lt (c 0 0) z then wk hi47' _ else wk lo47' _
@[inline] def LT (Y1 Y2 : I64 2097152) (W : I64 34359738368) (R : I64 524288) (x y : I64 8192) (A B : I64 5120) : Lt :=
  up64 (sub (add (mul x (sub (mul (c 8192 8192) Y1) (mul A W))) (mul y (sub (mul (c 8192 8192) Y2) (mul B W)))) (mul (c 2 2) (mul R R)))
/-- the lower bounds at the vertices -/
def lowL (V1 V2 U1 U2 : I64 5120) (x0 x1 : I64 196608) (y0 y1 : I64 98304) (sm : Option (I64 8192 × I64 8192 × I64 8192 × I64 8192)) (px py A sb : Float) : Option (Q8 Lt) :=
  match sm with
  | none => match prmS px py A sb with
    | none => none
    | some (Y1, Y2, W, R) => some (map8 (LS Y1 Y2 W R) x0 x1 y0 y1 V1 V2 U1 U2)
  | some (x0', x1', y0', y1') => match prmT px py A sb with
    | none => none
    | some (Y1, Y2, W, R) => some (map8 (LT Y1 Y2 W R) x0' x1' y0' y1' V1 V2 U1 U2)
/-- the new state with the lower bounds of a partner -/
def St.upd (s : St) (L : Q8 Lt) (bit : UInt8) (sure : Bool) (sc : Float) : St :=
  ⟨mnw s.a0 L.a0, mnw s.b0 L.b0, mnw s.c0 L.c0, mnw s.d0 L.d0, mnw s.a1 L.a1, mnw s.b1 L.b1, mnw s.c1 L.c1, mnw s.d1 L.d1, s.ms ||| bit, if sure then s.un else s.un ||| bit, s.poor, if s.sc < sc then sc else s.sc⟩
def St.bad (s : St) (bit : UInt8) : St := { s with ms := s.ms ||| bit, un := s.un ||| bit, poor := true }

/-- one partner. `none`: `M = 0` on the box and the interval -/
def part (n : Nd) (V1 V2 U1 U2 : I64 5120) (x0 x1 : I64 196608) (y0 y1 : I64 98304) (sm : Option (I64 8192 × I64 8192 × I64 8192 × I64 8192)) (bit : UInt8) (s : St) : Option St :=
  if (map8 negV x0 x1 y0 y1 V1 V2 U1 U2).all (fun b _ => b) () () then some s else
  if (map8 (m0V n.r1) x0 x1 y0 y1 V1 V2 U1 U2).all (fun b _ => b) () () then none else
  match hintP V1 V2 U1 U2 x0 x1 y0 y1 with
  | (px, py, A, sb, sc) =>
  match lowL V1 V2 U1 U2 x0 x1 y0 y1 sm px py A sb with
  | none => some (s.bad bit)
  | some L =>
    if L.all (fun v e => le e v) n.e20 n.e21 then some s else
    if L.all (fun v _ => le lo45 v) () () then some (s.upd L bit (L.all (fun v e => le e v) n.t0 n.t1) sc)
    else some (s.bad bit)

/-- the partners `j < m` of the mask -/
def parts (n : Nd) (V1 V2 U1 U2 : I64 5120) (b : Bx) (mask : UInt8) : Nat → St → Option St
  | 0, s => some s
  | j + 1, s =>
    let bit := (1 : UInt8) <<< (UInt8.ofNat j)
    if mask &&& bit = 0 then parts n V1 V2 U1 U2 b mask j s else
    let o := offX j; let o' := offY j
    let sm := if j = 0 && b.x1.z ≤ 4096 then (match ofI? 8192 (by decide) b.x0.z, ofI? 8192 (by decide) b.x1.z, ofI? 8192 (by decide) b.y0.z, ofI? 8192 (by decide) b.y1.z with
      | some x0, some x1, some y0, some y1 => some (x0, x1, y0, y1)
      | _, _, _, _ => none) else none
    match part n V1 V2 U1 U2 (add b.x0 o) (add b.x1 o) (add b.y0 o') (add b.y1 o') sm bit s with
    | none => none
    | some s => parts n V1 V2 U1 U2 b mask j s

/-- `K₁ (e₁ - L)⁺ + K₂ (e₂ - L)⁺`, `2^-24` -/
@[inline] def dpos (e : I64 52776558133248) (L : I64 140737488355328) : I64 92274689 :=
  if le L e then up21 (sub e L) 92274689 else c 0 _
@[inline] def yv (e1 e2 : I64 52776558133248) (L : I64 140737488355328) : I64 193514048585728 :=
  wk (add (mul (c 142922 142922) (dpos e1 L)) (mul (c 1954230 1954230) (dpos e2 L))) _

/-! ## The edge of `M` -/
/-- `D = r |c|² - 2 (v, c)` is negative before (after) the place `U + G₁ ξ₁ + G₂ ξ₂` of the interval, for the points `(C + H ξ) / 2^17`, `|ξ| ≤ 1`; `U`, `G` in units `2^-20` of the interval -/
def edgeOK (C1 C2 H1 H2 V1 V2 W1 W2 r dr U G1 G2 : Int) (up : Bool) : Bool :=
  let A := r * 1048576 + U * dr; let N := C1 * C1 + 3 * (C2 * C2)
  let B1 := V1 * 1048576 + U * W1; let B2 := V2 * 1048576 + U * W2; let WC := W1 * C1 + W2 * C2
  let q := H1 * H1 + 3 * (H2 * H2); let l := 2 * (C1.natAbs * H1) + 6 * (C2.natAbs * H2); let g : Int := (G1.natAbs + G2.natAbs : Nat)
  let F0 := A * N - 134217728 * (B1 * C1 + B2 * C2)
  let F1 := A * (2 * (C1 * H1)) + dr * (G1 * N) - 134217728 * (B1 * H1 + G1 * WC)
  let F2 := A * (6 * (C2 * H2)) + dr * (G2 * N) - 134217728 * (B2 * H2 + G2 * WC)
  let Re := A * q + dr * (g * (l + q)) + 134217728 * (g * (W1.natAbs * H1 + W2.natAbs * H2))
  let S := dr * N - 134217728 * WC; let S := if up then S else - S
  decide (0 ≤ H1) && decide (0 ≤ H2) && decide (0 ≤ dr) && decide (0 ≤ A) && decide (F0 + F1.natAbs + F2.natAbs + Re ≤ 0) &&
  decide ((dr * (2 * (C1 * H1)) - 134217728 * (W1 * H1)).natAbs + (dr * (6 * (C2 * H2)) - 134217728 * (W2 * H2)).natAbs + dr * q < S)

/-- length of the part with `M = 1` at a corner -/
@[inline] def lam (U g : Int) (up : Bool) : Int := let z := if up then 1048576 - (U + g) else U + g; if z ≤ 0 then 0 else z
@[inline] def lx (z : I64 1572864) (y : I64 167772161) (p : I64 1024) : I64 1152921504606846976 := wk (mul (mul z y) p) _

/-- hint for the edge: place, gradient, loss of the corners outside -/
def edgeH (C1 C2 H1 H2 V1 V2 W1 W2 r dr : Float) : Float × Float × Float × Bool :=
  let c1 := C1 / 131072; let c2 := C2 / 131072; let h1 := H1 / 131072; let h2 := H2 / 131072; let v1 := V1 / 2048; let v2 := V2 / 2048; let w1 := W1 / 2048; let w2 := W2 / 2048; let r0 := r / 1048576; let dr := dr / 1048576
  let N := c1 * c1 + 3 * c2 * c2; let D0 := r0 * N - 2 * (v1 * c1 + v2 * c2); let dl := dr * N - 2 * (w1 * c1 + w2 * c2); let ad := dl.abs
  if ad < h4 then (0, 0, 0, true) else
  let u := - D0 / dl; let rs := r0 + u * dr; let g1 := -2 * (rs * c1 - (v1 + u * w1)) / dl * h1; let g2 := -2 * (rs * 3 * c2 - (v2 + u * w2)) / dl * h2
  let R := g1.abs + g2.abs; let q := h1 * h1 + 3 * h2 * h2; let cd := 2 * (h1 * c1.abs + 3 * h2 * c2.abs)
  let kp := (rs * q + dr * R * (cd + q) + 2 * R * (h1 * w1.abs + h2 * w2.abs)) / ad * h5 + h6
  (if dl > 0 then u - kp else u + kp, g1, g2, decide (dl > 0))

@[inline] def isOne (m : UInt8) : Nat := if m = 1 then 0 else if m = 2 then 1 else if m = 4 then 2 else if m = 8 then 3 else if m = 16 then 4 else if m = 32 then 5 else if m = 64 then 6 else 7

structure Par where
  tol : Float
  tE : Float
  lmin : Nat
  lmax : Nat

inductive Res where
  | val (r : R4)
  | split (mask : UInt8)

@[inline] def mx4 {a : Nat} (x y z w : I64 a) : I64 a := mx (mx x y) (mx z w)

/-- the numbers of the box for the edge of the partner `j`: twice the center, half widths (units `2^-16`) -/
@[inline] def edC (b : Bx) (j : Nat) : I64 (65536 + 65536 + (131072 + 131072)) × I64 (32768 + 32768 + (65536 + 65536)) × I64 (65536 + 65536) × I64 (32768 + 32768) :=
  let ox := offX j; let oy := offY j
  (add (add b.x0 b.x1) (add ox ox), add (add b.y0 b.y1) (add oy oy), sub b.x1 b.x0, sub b.y1 b.y0)
/-- hint for the edge of `M` for the partner `j`: place and gradient (units `2^-20` of the interval), side; `Yb` bounds the sum over the bands, `m`: largest value (a hint) that is of use -/
def edgeP (n : Nd) (V1 V2 U1 U2 : I64 5120) (b : Bx) (j : Nat) (Yb : I64 193514048585728) (m : Float) (ok : Float → Bool → Bool) : Option (Int × Int × Int × Bool) :=
  match edC b j with
  | (C1, C2, H1, H2) =>
  let W1 := sub U1 V1; let W2 := sub U2 V2; let dr := sub n.r1 n.r0
  match edgeH C1.fl C2.fl H1.fl H2.fl V1.fl V2.fl W1.fl W2.fl n.r0.fl dr.fl with
  | (h0, h1, h2, up) =>
  let R := h1.abs + h2.abs; let u := if up then 1 - h0 else h0
  let av := if u ≤ -R then 0 else if R ≤ u then u else (u + R) * (u + R) / (4 * R)
  if !(R < 64 && h0.abs < 64 && 2 * Yb.fl * n.pw.fl * av * SCL ≤ m && ok R up) then none else
  some ((h0 * 1048576).toInt64.toInt, (h1 * 1048576).toInt64.toInt, (h2 * 1048576).toInt64.toInt, up)
/-- the bound by the edge, if `edgeOK` -/
def edgeV (n : Nd) (V1 V2 U1 U2 : I64 5120) (b : Bx) (j : Nat) (Yb : I64 193514048585728) (U G1 G2 : Int) (up : Bool) : Option R4 :=
  match edC b j with
  | (C1, C2, H1, H2) =>
  if edgeOK C1.z C2.z H1.z H2.z V1.z V2.z (sub U1 V1).z (sub U2 V2).z n.r0.z (sub n.r1 n.r0).z U G1 G2 up then do
    let y := up21 (add Yb Yb) 184549379
    let y ← cut? 167772161 (2 * y.v) (-167772161) 167772161 -- `2 Yb`, in units `2^20`
    let la ← ofI? 1572864 (by decide) (lam U (- G1 - G2) up)
    let lb ← ofI? 1572864 (by decide) (lam U (G1 - G2) up)
    let lc ← ofI? 1572864 (by decide) (lam U (- G1 + G2) up)
    let ld ← ofI? 1572864 (by decide) (lam U (G1 + G2) up)
    return ⟨lx la y n.pw, lx lb y n.pw, lx lc y n.pw, lx ld y n.pw⟩
  else none
def edge (n : Nd) (V1 V2 U1 U2 : I64 5120) (b : Bx) (j : Nat) (Yb : I64 193514048585728) (m : Float) (ok : Float → Bool → Bool) : Option R4 :=
  match edgeP n V1 V2 U1 U2 b j Yb m ok with
  | none => none
  | some (U, G1, G2, up) => edgeV n V1 V2 U1 U2 b j Yb U G1 G2 up

@[inline] def tr (n : Nd) (x y : I64 193514048585728) (g : I64 140737488355328) : I64 1152921504606846976 := wk (mul (add (add x y) g) n.pw) _

/-- the values of `K₁ (e₁ - L)⁺ + K₂ (e₂ - L)⁺` at the vertices (by the chord of `1/w` if poor) -/
def yS (n : Nd) (s : St) : Q8 (I64 193514048585728) :=
  let z0 := yv n.e10 n.e20 (wk n.q0 _); let z1 := yv n.e11 n.e21 (wk n.q1 _)
  if s.poor then ⟨z0, z0, z0, z0, z1, z1, z1, z1⟩ else
  ⟨yv n.e10 n.e20 s.a0, yv n.e10 n.e20 s.b0, yv n.e10 n.e20 s.c0, yv n.e10 n.e20 s.d0, yv n.e11 n.e21 s.a1, yv n.e11 n.e21 s.b1, yv n.e11 n.e21 s.c1, yv n.e11 n.e21 s.d1⟩
/-- the trapezoids, with the bonus `g` if `M` is sure -/
def rS (n : Nd) (s : St) (y : Q8 (I64 193514048585728)) : R4 :=
  let g : I64 140737488355328 := if s.un = 0 then wk (add n.g0 n.g1) _ else c 0 _
  ⟨tr n y.a0 y.a1 g, tr n y.b0 y.b1 g, tr n y.c0 y.c1 g, tr n y.d0 y.d1 g⟩
/-- hint: loss by kinks, ends against the middle, at the corner `a` -/
def kinkOK (P : Par) (n : Nd) (s : St) (y : Q8 (I64 193514048585728)) : Bool :=
  let L := fun (x y : I64 140737488355328) => (x.fl + y.fl) * h2
  let km := fun (x y : I64 140737488355328) (e e' : I64 52776558133248) => let m := (e.fl + e'.fl) * h2 - L x y; if m > 0 then m else 0
  let mid := 142922 * km s.a0 s.a1 n.e10 n.e11 + 1954230 * km s.a0 s.a1 n.e20 n.e21
  let kink := ((y.a0.fl + y.a1.fl) - mid / 1048576) * n.pw.fl * SCL
  n.cr + h7 * n.pw.fl * h8 * h9 * s.sc * s.sc + kink ≤ P.tol
/-- the edge for the one unsure partner -/
def edgeS (P : Par) (n : Nd) (lev : Nat) (V1 V2 U1 U2 : I64 5120) (b : Bx) (s : St) (y : Q8 (I64 193514048585728)) (av : Float) : Option R4 :=
  let j := isOne s.un
  if j < 7 then
    let z0 := yv n.e10 n.e20 (wk n.q0 _); let z1 := yv n.e11 n.e21 (wk n.q1 _)
    let Yb := mx (mx4 y.a0 y.b0 y.c0 y.d0) (mx4 y.a1 y.b1 y.c1 y.d1); let Zb := mx z0 z1
    let Y := mn Yb Zb; let l0 := mn (mn (mn y.a0 y.b0) (mn y.c0 y.d0)) z0; let l1 := mn (mn (mn y.a1 y.b1) (mn y.c1 y.d1)) z1
    edge n V1 V2 U1 U2 b j Y av fun R up =>
      let est := (Y.fl - (if up then l1.fl else l0.fl)) * n.pw.fl * SCL + n.cr + h7 * n.pw.fl * h8 * h9 * s.sc * s.sc
      R < 1 && (est ≤ P.tol || R > h11 && est ≤ P.tE) || P.lmax ≤ lev
  else none
@[inline] def R4.fs (r : R4) : Float := r.va.fl + r.vb.fl + r.vc.fl + r.vd.fl

/-- `F_S` on one interval -/
def ival (P : Par) (n : Nd) (lev : Nat) (V1 V2 U1 U2 : I64 5120) (b : Bx) (mask : UInt8) (s0 : St) : Option Res :=
  match parts n V1 V2 U1 U2 b mask 7 s0 with
  | none => some (.val .zero)
  | some s =>
    if s.ms = 0 && lev < 4 || lev < P.lmin then some (.split s.ms) else
    let y := yS n s
    let r := rS n s y
    if s.ms = 0 then some (.val r) else
    if s.un = 0 then
      if P.lmax ≤ lev || kinkOK P n s y then some (.val r) else some (.split s.ms)
    else
      let av := (mx4 r.va r.vb r.vc r.vd).fl * SCL
      if av ≤ h10 * P.tol then some (.val r) else
      match edgeS P n lev V1 V2 U1 U2 b s y av with
      | some q => if q.fs ≤ r.fs then some (.val q) else if P.lmax ≤ lev then some (.val r) else some (.split s.ms)
      | none => if P.lmax ≤ lev then some (.val r) else some (.split s.ms)

/-- the interval `id = 2^(10-f) + i` of length `2^f` -/
def recG (iv : Nd → Nat → I64 5120 → I64 5120 → I64 5120 → I64 5120 → Bx → UInt8 → Option Res) (T : Array (Option Nd)) (F : Fr) (b : Bx) : (f id : Nat) → UInt8 → Option R4
  | f, id, m =>
    match T.getD id none with
    | none => none
    | some n =>
      match iv n (10 - f) (vat F.A1 F.B1 n.j0) (vat F.A2 F.B2 n.j0) (vat F.A1 F.B1 n.j1) (vat F.A2 F.B2 n.j1) b m with
      | none => none
      | some (.val r) => some r
      | some (.split m) =>
        match f with
        | 0 => none
        | f + 1 => match recG iv T F b f (2 * id) m with
          | none => none
          | some x => match recG iv T F b f (2 * id + 1) m with
            | none => none
            | some y => x.add y
def sumF (g : Fr → Option R4) : List Fr → R4 → Option R4
  | [], r => some r
  | F :: l, r => match g F with
    | none => none
    | some x => match r.add x with
      | none => none
      | some r => sumF g l r
def boxG (iv : Nd → Nat → I64 5120 → I64 5120 → I64 5120 → I64 5120 → Bx → UInt8 → Option Res) (T : Array (Option Nd)) (b : Bx) : Option R4 :=
  sumF (fun F => recG iv T F b 10 1 127) frs.toList .zero
def boxS (P : Par) (T : Array (Option Nd)) (b : Bx) : Option R4 := boxG (fun n l V1 V2 U1 U2 b m => ival P n l V1 V2 U1 U2 b m .init) T b

/-! ## The cell at the lattice point `0`: thin cones `x₂ / x₁ ∈ [κ, κ + 1] / 768` -/
/-- partner `0` on a cone: `0`: `M = 0`; `1`: without effect; `2`: nothing known -/
@[inline] def coneT (n : Nd) (k0 k1 : I64 1024) (V1 V2 U1 U2 : I64 5120) (b : Bx) : Nat :=
  let a := add (mul (c 768 768) V1) (mul V2 k0); let a' := add (mul (c 768 768) V1) (mul V2 k1)
  let d := add (mul (c 768 768) U1) (mul U2 k0); let d' := add (mul (c 768 768) U1) (mul U2 k1)
  let z := c 0 0; let e := c 65536 65536; let r := mul n.r1 b.x1
  if le a z && le a' z && le d z && le d' z then 1
  else if lt r (mul e a) && lt r (mul e a') && lt r (mul e d) && lt r (mul e d') then 0 else 2
def St.poor0 : St := { St.init with ms := 1, un := 1, poor := true }
def coneS (P : Par) (k0 k1 : I64 1024) (n : Nd) (lev : Nat) (V1 V2 U1 U2 : I64 5120) (b : Bx) (m : UInt8) : Option Res :=
  if m &&& 1 = 0 then ival P n lev V1 V2 U1 U2 b m .init else
  match coneT n k0 k1 V1 V2 U1 U2 b with
  | 0 => some (.val .zero)
  | 1 => ival P n lev V1 V2 U1 U2 b (m &&& 254) .init
  | _ => ival P n lev V1 V2 U1 U2 b (m &&& 254) .poor0
def R4.max (x y : R4) : R4 := ⟨mx x.va y.va, mx x.vb y.vb, mx x.vc y.vc, mx x.vd y.vd⟩
/-- maximum over the cones `k < m` -/
def cones (g : I64 1024 → I64 1024 → Option R4) : Nat → Option R4 → Option R4
  | 0, r => r
  | k + 1, r => match I64.ofI? 1024 (by decide) k, I64.ofI? 1024 (by decide) (k + 1 : Nat) with
    | some k0, some k1 => match g k0 k1 with
      | none => none
      | some x => cones g k (match r with | none => some x | some r => some (r.max x))
    | _, _ => none
end SigmaFifteen.FarR.OneB
