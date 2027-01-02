import Solutions.Sigma15R.PpC
/-! # Polynomial side of the pairs: the affine form on a small cell (program, no Mathlib)

Horner's rule with truncated polynomials of second order in `δ`, the distance to the center of the cell, and a bound of everything of higher order.
Values in units `2^-28`, `u, v, w` and `δ` in units `2^-19`, products `δ³` in units `2^-30`. -/
set_option autoImplicit false
namespace SigmaFifteen.FarR.Pair.Pp
open SigmaFifteen.FarR.OneB (I64)

@[inline] def aa (x : Int64) : Int64 := if x < 0 then 0 - x else x
/-- the bound `2^40` of all values: the largest product (`y1 · l` in `mq`, factors `< 4.5 · 2^40 + 3` and `≤ 3/2 · 2^19`) stays below `0.43 · 2^63` -/
@[inline] def f42 (x : Int64) : Bool := decide (-1099511627776 ≤ x) && decide (x ≤ 1099511627776)
/-- product of a value and a number in units `2^-19` -/
@[inline] def m19 (x y : Int64) : Int64 := (x * y) >>> 19
/-- upper bound of `|h| D`, `D` in units `2^-30` -/
@[inline] def hD (h D : Int64) : Int64 := (((aa h) >>> 14 + 1) * D) >>> 16 + 1
/-- `x y z`, rounded up, units `2^-30` -/
@[inline] def tri3 (x y z : Int64) : Int64 := (((x * y) >>> 8 + 1) * z) >>> 19 + 1

structure J1 where
  v : Int64
  g : Int64
  h : Int64
  r : Int64
  ok : Bool
structure J2 where
  v : Int64
  g1 : Int64
  g2 : Int64
  h11 : Int64
  h12 : Int64
  h22 : Int64
  r : Int64
  ok : Bool
structure J3 where
  v : Int64
  g1 : Int64
  g2 : Int64
  g3 : Int64
  h11 : Int64
  h12 : Int64
  h13 : Int64
  h22 : Int64
  h23 : Int64
  h33 : Int64
  r : Int64
  ok : Bool

/-- `a + p (c + δ)`; `e = |c| + Δ` -/
@[inline] def st1 (c e D : Int64) (a : Int64) (p : J1) : J1 :=
  let v := a + m19 p.v c; let g := p.v + m19 p.g c; let h := p.g + m19 p.h c
  let r := m19 p.r e + hD p.h D + 6
  ⟨v, g, h, r, p.ok && f42 v && f42 g && f42 h && f42 r⟩
def pU (c e D : Int64) (A : Array Int64) (o : Nat) : Nat → J1 → J1
  | 0, p => p
  | n + 1, p => pU c e D A o n (st1 c e D A[o + n]! p)
@[inline] def rowU (c e D : Int64) (A : Array Int64) (o n : Nat) : J1 := let x := A[o + n]!; pU c e D A o n ⟨x, 0, 0, 0, f42 x⟩

@[inline] def st2 (c e D1 D2 D3 : Int64) (a : J1) (p : J2) : J2 :=
  let v := a.v + m19 p.v c; let g1 := a.g + m19 p.g1 c; let g2 := p.v + m19 p.g2 c
  let h11 := a.h + m19 p.h11 c; let h12 := p.g1 + m19 p.h12 c; let h22 := p.g2 + m19 p.h22 c
  let r := a.r + m19 p.r e + hD p.h11 D1 + hD p.h12 D2 + hD p.h22 D3 + 12
  ⟨v, g1, g2, h11, h12, h22, r, p.ok && a.ok && f42 v && f42 g1 && f42 g2 && f42 h11 && f42 h12 && f42 h22 && f42 r⟩
/-- the data of a cell: centers, spreads, third powers -/
structure Cl where
  c1 : Int64
  c2 : Int64
  c3 : Int64
  e1 : Int64
  e2 : Int64
  e3 : Int64
  d111 : Int64
  d112 : Int64
  d122 : Int64
  d222 : Int64
  d113 : Int64
  d123 : Int64
  d223 : Int64
  d133 : Int64
  d233 : Int64
  d333 : Int64
def pV (q : Cl) (A : Array Int64) (o t : Nat) : Nat → J2 → J2
  | 0, p => p
  | n + 1, p => pV q A o t n (st2 q.c2 q.e2 q.d112 q.d122 q.d222 (rowU q.c1 q.e1 q.d111 A (o + 8 * n) (t - n)) p)
@[inline] def j12 (a : J1) : J2 := ⟨a.v, a.g, 0, a.h, 0, 0, a.r, a.ok⟩
/-- the polynomial in `u, v` of degree `t` -/
def rowV (q : Cl) (A : Array Int64) (o t : Nat) : J2 := pV q A o t t (j12 (rowU q.c1 q.e1 q.d111 A (o + 8 * t) 0))
@[inline] def st3 (q : Cl) (a : J2) (p : J3) : J3 :=
  let c := q.c3
  let v := a.v + m19 p.v c; let g1 := a.g1 + m19 p.g1 c; let g2 := a.g2 + m19 p.g2 c; let g3 := p.v + m19 p.g3 c
  let h11 := a.h11 + m19 p.h11 c; let h12 := a.h12 + m19 p.h12 c; let h22 := a.h22 + m19 p.h22 c
  let h13 := p.g1 + m19 p.h13 c; let h23 := p.g2 + m19 p.h23 c; let h33 := p.g3 + m19 p.h33 c
  let r := a.r + m19 p.r q.e3 + hD p.h11 q.d113 + hD p.h12 q.d123 + hD p.h22 q.d223 + hD p.h13 q.d133 + hD p.h23 q.d233 + hD p.h33 q.d333 + 20
  ⟨v, g1, g2, g3, h11, h12, h13, h22, h23, h33, r, p.ok && a.ok && f42 v && f42 g1 && f42 g2 && f42 g3 && f42 h11 && f42 h12 && f42 h13 && f42 h22 && f42 h23 && f42 h33 && f42 r⟩
def pW (q : Cl) (A : Array Int64) : Nat → J3 → J3
  | 0, p => p
  | n + 1, p => pW q A n (st3 q (rowV q A (64 * n) (7 - n)) p)
@[inline] def j23 (a : J2) : J3 := ⟨a.v, a.g1, a.g2, 0, a.h11, a.h12, 0, a.h22, 0, 0, a.r, a.ok⟩
def poly (q : Cl) (A : Array Int64) : J3 := pW q A 7 (j23 (rowV q A 448 0))

/-- the distance to the center of a variable: center, four coefficients, remainder; units `2^-19` -/
structure Dv where
  c : Int64
  l0 : Int64
  l1 : Int64
  l2 : Int64
  l3 : Int64
  r : Int64
  /-- `|l0| + .. + r` -/
  s : Int64
@[inline] def mkD (X : TM) (x0 k e : Int64) : Dv :=
  let l0 := X.l0.v * k; let l1 := X.l1.v * k; let l2 := X.l2.v * k; let l3 := X.l3.v * k; let r := (X.r.v + e) * k
  ⟨(X.c.v - x0) * k, l0, l1, l2, l3, r, aa l0 + aa l1 + aa l2 + aa l3 + r⟩
/-- inside the base cell, with a slack of 1/2 of its half width -/
@[inline] def Dv.ok (d : Dv) : Bool := decide (aa d.c + d.s ≤ 786432)
@[inline] def hf (x : Int64) : Int64 := x >>> 1
/-- coefficients of the quadratic form: `y i = ∑_{j ≥ i} h i j l j` -/
@[inline] def y1 (p : J3) (a b c : Int64) : Int64 := m19 p.h11 a + m19 p.h12 b + m19 p.h13 c
@[inline] def y2 (p : J3) (b c : Int64) : Int64 := m19 p.h22 b + m19 p.h23 c
@[inline] def y3 (p : J3) (c : Int64) : Int64 := m19 p.h33 c
@[inline] def rr (p : J3) (a b c : Dv) : Int64 :=
  m19 (aa p.g1) a.r + m19 (aa p.g2) b.r + m19 (aa p.g3) c.r + m19 (m19 (aa p.h11) a.s) (2 * a.r) + m19 (m19 (aa p.h22) b.s) (2 * b.r) + m19 (m19 (aa p.h33) c.s) (2 * c.r)
    + m19 (m19 (aa p.h12) a.s) b.r + m19 (m19 (aa p.h12) b.s) a.r + m19 (m19 (aa p.h13) a.s) c.r + m19 (m19 (aa p.h13) c.s) a.r + m19 (m19 (aa p.h23) b.s) c.r + m19 (m19 (aa p.h23) c.s) b.r
/-- the quadratic form at one vector -/
@[inline] def mq (p : J3) (a b c : Int64) : Int64 := m19 (y1 p a b c) a + m19 (y2 p b c) b + m19 (y3 p c) c
/-- its polar form at two vectors -/
@[inline] def mx (p : J3) (a b c a' b' c' : Int64) : Int64 :=
  m19 (y1 p a b c) a' + m19 (y1 p a' b' c') a + (m19 (y2 p b c) b' + m19 (y2 p b' c') b) + (m19 (y3 p c) c' + m19 (y3 p c') c)
@[inline] def lg (p : J3) (a b c : Int64) : Int64 := m19 p.g1 a + m19 p.g2 b + m19 p.g3 c
/-- the data of the cell -/
@[inline] def mkCl (a b c : Dv) : Cl := ⟨a.c, b.c, c.c, aa a.c + a.s, aa b.c + b.s, aa c.c + c.s, tri3 a.s a.s a.s, tri3 a.s a.s b.s, tri3 a.s b.s b.s, tri3 b.s b.s b.s,
  tri3 a.s a.s c.s, tri3 a.s b.s c.s, tri3 b.s b.s c.s, tri3 a.s c.s c.s, tri3 b.s c.s c.s, tri3 c.s c.s c.s⟩
/-- the affine form in the parameters of the cell -/
def pull (p : J3) (a b c : Dv) (P0 err : Int64) : Option TM :=
  let m0 := mq p a.l0 b.l0 c.l0; let m1 := mq p a.l1 b.l1 c.l1; let m2 := mq p a.l2 b.l2 c.l2; let m3 := mq p a.l3 b.l3 c.l3
  let m01 := mx p a.l0 b.l0 c.l0 a.l1 b.l1 c.l1; let m02 := mx p a.l0 b.l0 c.l0 a.l2 b.l2 c.l2; let m03 := mx p a.l0 b.l0 c.l0 a.l3 b.l3 c.l3
  let m12 := mx p a.l1 b.l1 c.l1 a.l2 b.l2 c.l2; let m13 := mx p a.l1 b.l1 c.l1 a.l3 b.l3 c.l3; let m23 := mx p a.l2 b.l2 c.l2 a.l3 b.l3 c.l3
  let C := (p.v + hf (m0 + m1 + m2 + m3)) >>> 7 + P0 >>> 9
  let L0 := lg p a.l0 b.l0 c.l0 >>> 7; let L1 := lg p a.l1 b.l1 c.l1 >>> 7; let L2 := lg p a.l2 b.l2 c.l2 >>> 7; let L3 := lg p a.l3 b.l3 c.l3 >>> 7
  let R := (p.r + rr p a b c + hf (aa m0 + aa m1 + aa m2 + aa m3) + (aa m01 + aa m02 + aa m03 + aa m12 + aa m13 + aa m23) + 240) >>> 7 + 8 + err
  if h : p.ok = true ∧ TM.fit C = true ∧ TM.fit L0 = true ∧ TM.fit L1 = true ∧ TM.fit L2 = true ∧ TM.fit L3 = true ∧ TM.fit R = true then
    some ⟨⟨C, TM.fit_h h.2.1⟩, ⟨L0, TM.fit_h h.2.2.1⟩, ⟨L1, TM.fit_h h.2.2.2.1⟩, ⟨L2, TM.fit_h h.2.2.2.2.1⟩, ⟨L3, TM.fit_h h.2.2.2.2.2.1⟩, ⟨R, TM.fit_h h.2.2.2.2.2.2⟩, true⟩
  else none
/-- product of nonnegative numbers in units `2^-19`, rounded up -/
@[inline] def up (x y : Int64) : Int64 := m19 x y + 1
/-- The error bound `err` of the base cell holds up to `65/64` of the half width. All its parts are of degree at most 8 in the local variables:
if they are up to `e ≤ 786432` (unit `2^-19`), the bound is `err σ^8`, `σ = max 1 (e / 532480)`; `516223 = ⌈2^19 · 64/65⌉`. -/
@[inline] def er8 (e err : Int64) : Int64 :=
  if e ≤ 532480 then err else let t := up e 516223; let t := up t t; let t := up t t; let t := up t t; up err t
/-- the larger number -/
@[inline] def mxx (x y : Int64) : Int64 := if x ≤ y then y else x
/-- **the affine form of `TP / 32`** -/
def tpTM (bp : BP) (X1 X2 Ps : TM) : Option TM :=
  let a := mkD X1 bp.x0 2 0; let b := mkD X2 bp.y0 4 0; let c := mkD Ps bp.z0 (1 <<< Int64.ofNat (bp.hs - 7)) 1
  if X1.ok && X2.ok && Ps.ok && a.ok && b.ok && c.ok then
    let q := mkCl a b c
    pull (poly q bp.c) a b c bp.P0 (er8 (mxx (mxx q.e1 q.e2) q.e3) bp.err)
  else none
end SigmaFifteen.FarR.Pair.Pp
