import Solutions.Sigma15.SxPNum
import Solutions.Sigma15.NumU
/-!
# The tests on a box with machine integers
Polynomials in the coordinates `x, y` of the box and the coordinate `z` of the distance, up to degree 2, at scale `2 ^ 40`, rounded; the rounding is part of the bounds.
-/
set_option autoImplicit false
namespace SigmaFifteen.Sx
open I
/-- a small natural number as a floating point number (`Nat.toFloat` works with decimal digits) -/
@[inline] def nf (n : Nat) : Float := n.toUInt64.toFloat

abbrev B28 : Nat := 268435456          -- 1 at scale 2^28
abbrev BY : Nat := 322122547          -- 1.2
abbrev BT : Nat := 134217727           -- coefficients of θ
abbrev BL : Nat := 16911433728        -- 63
abbrev BU : Nat := 142936511610880    -- 130 at scale 2^40
abbrev BN : Nat := 9007199254740992   -- 2^53
abbrev BG : Nat := 288230376151711744 -- 2^58

/-- a polynomial `a + b x + c y + d x² + e x y + f y²`, scale `2 ^ 28` -/
structure P6 where
  (a : I BY) (b c d e f : I BT)
/-- coefficients of `1, x, y, z, xx, xy, yy, xz, yz, zz` -/
structure P10 (A : Nat) where
  (a x y z xx xy yy xz yz zz : I A)
/-- `a + x x + y y + z z` -/
structure L4 (B : Nat) where
  (a x y z : I B)

@[inline] def add2 {A M : Nat} (C : Nat) (a b : I A) (_h : 3 * A ≤ C ∧ C ≤ W63) : I C := wk C (add a b (by omega)) (by omega)
@[inline] def add3 {A : Nat} (C : Nat) (a b c : I A) (_h : 3 * A ≤ C ∧ C ≤ W63) : I C := wk C (add (add a b (by omega)) c (by omega)) (by omega)
/-- the product with a linear polynomial, without the terms of degree 3 -/
@[inline] def P10.mulL {A B : Nat} (M C : Nat) (p : P10 A) (l : L4 B) (h : MOK A B M := by decide) (h' : 3 * M ≤ C ∧ C ≤ W63 := by decide) : P10 C where
  a := wk C (m M p.a l.a h) (by omega)
  x := add2 (M := M) C (m M p.a l.x h) (m M p.x l.a h) h'
  y := add2 (M := M) C (m M p.a l.y h) (m M p.y l.a h) h'
  z := add2 (M := M) C (m M p.a l.z h) (m M p.z l.a h) h'
  xx := add2 (M := M) C (m M p.x l.x h) (m M p.xx l.a h) h'
  xy := add3 C (m M p.x l.y h) (m M p.y l.x h) (m M p.xy l.a h) h'
  yy := add2 (M := M) C (m M p.y l.y h) (m M p.yy l.a h) h'
  xz := add3 C (m M p.x l.z h) (m M p.z l.x h) (m M p.xz l.a h) h'
  yz := add3 C (m M p.y l.z h) (m M p.z l.y h) (m M p.yz l.a h) h'
  zz := add2 (M := M) C (m M p.z l.z h) (m M p.zz l.a h) h'
@[inline] def P10.add {A B : Nat} (p : P10 A) (q : P10 B) (h : A + B ≤ W63 := by decide) : P10 (A + B) :=
  ⟨I.add p.a q.a h, I.add p.x q.x h, I.add p.y q.y h, I.add p.z q.z h, I.add p.xx q.xx h, I.add p.xy q.xy h, I.add p.yy q.yy h, I.add p.xz q.xz h, I.add p.yz q.yz h, I.add p.zz q.zz h⟩
@[inline] def P10.sub {A B : Nat} (p : P10 A) (q : P10 B) (h : A + B ≤ W63 := by decide) : P10 (A + B) :=
  ⟨I.sub p.a q.a h, I.sub p.x q.x h, I.sub p.y q.y h, I.sub p.z q.z h, I.sub p.xx q.xx h, I.sub p.xy q.xy h, I.sub p.yy q.yy h, I.sub p.xz q.xz h, I.sub p.yz q.yz h, I.sub p.zz q.zz h⟩
@[inline] def P10.wk {A : Nat} (C : Nat) (p : P10 A) (h : A ≤ C := by decide) : P10 C :=
  ⟨I.wk C p.a h, I.wk C p.x h, I.wk C p.y h, I.wk C p.z h, I.wk C p.xx h, I.wk C p.xy h, I.wk C p.yy h, I.wk C p.xz h, I.wk C p.yz h, I.wk C p.zz h⟩

/-- a box: the polynomials of the point and of its distance; the errors are in `b` -/
structure Bx where
  b : Num.Box
  (X Y Q : P6)
/-- a cell of distances: `r` at scale `2 ^ 28`, `r²` at scale `2 ^ 40` -/
structure Ce where
  C : Num.Cell
  R : L4 17179869184
  (s0 s1 s2 : I BN)
/-- a lattice point: coordinates at scale `2 ^ 28`, squared length, also at scale `2 ^ 40` -/
structure Dk where
  (X J : I BL) (N : I BN) (n : Nat)

/-- `(c a + s b) / 2 ^ 16` for the coefficients of degree 1 and 2 -/
@[inline] def cs (c s : I B28) (a b : I BT) : I BU := wk BU (shr 16 (add (mul c a) (mul s b)))
/-- `(c, s) · (l - y)` -/
@[inline] def uP (B : Bx) (D : Dk) (c s : I B28) : P10 BU :=
  ⟨wk BU (add (shr 16 (mul c (sub D.X B.X.a))) (shr 16 (mul s (sub D.J B.Y.a)))), neg (cs c s B.X.b B.Y.b), neg (cs c s B.X.c B.Y.c), 0,
    neg (cs c s B.X.d B.Y.d), neg (cs c s B.X.e B.Y.e), neg (cs c s B.X.f B.Y.f), 0, 0, 0⟩
/-- `(c, s) × (l - y)` -/
@[inline] def vP (B : Bx) (D : Dk) (c s : I B28) : P10 BU :=
  ⟨wk BU (sub (shr 16 (mul c (sub D.J B.Y.a))) (shr 16 (mul s (sub D.X B.X.a)))), cs (neg c) s B.Y.b B.X.b, cs (neg c) s B.Y.c B.X.c, 0,
    cs (neg c) s B.Y.d B.X.d, cs (neg c) s B.Y.e B.X.e, cs (neg c) s B.Y.f B.X.f, 0, 0, 0⟩
@[inline] def lj (x j : I BL) (a b : I BT) : I BN := wk BN (neg (shr 15 (add (mul x a) (mul j b))))
/-- `|l|² - 2 y·l` -/
@[inline] def tB (B : Bx) (D : Dk) : P10 (3 * BN) :=
  ⟨wk _ (sub D.N (add (shr 15 (mul D.X B.X.a)) (shr 15 (mul D.J B.Y.a)))), wk _ (lj D.X D.J B.X.b B.Y.b), wk _ (lj D.X D.J B.X.c B.Y.c), 0,
    wk _ (lj D.X D.J B.X.d B.Y.d), wk _ (lj D.X D.J B.X.e B.Y.e), wk _ (lj D.X D.J B.X.f B.Y.f), 0, 0, 0⟩
@[inline] def r2P (C : Ce) : P10 BN := ⟨C.s0, 0, 0, C.s1, 0, 0, 0, 0, 0, C.s2⟩

/-- `T + 2 r (U + V θ - U θ² / 2)` -/
@[inline] def gP (C : Ce) (T : P10 (4 * BN)) (U V : P10 BU) (t : L4 BT) : P10 BG :=
  let UT := U.mulL 72000000000000 216000000000000 t
  let W := (V.add V).sub UT
  let W2 := (U.add U).add (W.mulL 252000000000000 756000000000000 t)
  (T.add (W2.mulL 67000000000000000 201000000000000000 C.R)).wk BG
/-- bound of the polynomial at scale `2 ^ 28` -/
@[inline] def absG (p : P10 BG) : Nat :=
  let c := add (add (add p.a p.a) p.xx) (add p.yy p.zz)
  (c.abs + (p.x.abs + p.y.abs + p.z.abs + p.xy.abs + p.xz.abs + p.yz.abs) * 2 + p.xx.abs + p.yy.abs + p.zz.abs) >>> 13 + 6
@[inline] def up (a : Nat) : Nat := a >>> 28 + 1
@[inline] def errA (b : Num.Box) (C : Num.Cell) (t : Nat) : Nat :=
  up (2 * C.rho * b.a2) + C.k0 +
    up (t * (up (2 * C.rp * b.a2) + up (2 * C.rho * (b.a1 + b.a2)) +
      up (t * (up (C.rp * (b.a1 + b.a2)) + up (C.rho * (b.a1 + b.a2 + C.Rp)) + up (t * (up (C.rp * C.Rp)))))))
/-- `a b / 2 ^ 28` without the large product -/
@[inline] def sh28 (a b : Nat) : Nat := ((a >>> 14) * b + ((a &&& 16383) * b) >>> 14) >>> 14
theorem sh28_eq (a b : Nat) : (a * b) >>> 28 = sh28 a b := by
  have h : a = 16384 * (a / 16384) + a % 16384 := (Nat.div_add_mod a 16384).symm
  have e : a &&& 16383 = a % 16384 := Nat.and_two_pow_sub_one_eq_mod a 14
  unfold sh28
  simp only [Nat.shiftRight_eq_div_pow, e, show (2 : Nat) ^ 14 = 16384 from rfl]
  have k : a * b = 16384 * (a / 16384 * b) + a % 16384 * b := by
    conv => lhs; rw [h, Nat.add_mul, Nat.mul_assoc]
  rw [show (2 : Nat) ^ 28 = 16384 * 16384 from rfl, ← Nat.div_div_eq_div_mul, k, Nat.mul_add_div (by decide)]
@[inline] def up' (a b : Nat) : Nat := sh28 a b + 1
@[inline] def errAF (b : Num.Box) (C : Num.Cell) (t : Nat) : Nat :=
  up (2 * C.rho * b.a2) + C.k0 +
    up (t * (up (2 * C.rp * b.a2) + up (2 * C.rho * (b.a1 + b.a2)) +
      up (t * (up (C.rp * (b.a1 + b.a2)) + up (C.rho * (b.a1 + b.a2 + C.Rp)) + up (t * (up' C.rp C.Rp))))))
@[csimp] theorem errA_eqF : @errA = @errAF := by
  funext b C t; unfold errA errAF up' up; rw [← sh28_eq]
@[inline] def errG (b : Num.Box) (C : Num.Cell) (t g : Nat) : Nat := let e := errA b C t; e + up (b.eY * (1879048192 + 2 * (g + e)))
@[inline] def errN (b : Num.Box) (C : Num.Cell) (N t g : Nat) : Nat :=
  if N ≤ 4 then let k := (if N = 0 then 0 else 1073741824) + 2 * C.rp + C.rho; if k ≤ 1879048192 then errA b C t + up (b.eY * k) else errG b C t g else errG b C t g
/-- deviation of an end from the bound `tot` of `|G|` and the slope `v`, as `Num.devK` -/
@[inline] def devK (rl Rp tot v e : Nat) : Nat :=
  let d0 := (tot <<< 28) / ((2 * rl * v) >>> 28 + 1) + 1
  let v' := v - ((Rp * (2 * d0)) >>> 28 + 1)
  let w := (2 * rl * v') >>> 28
  if w = 0 then 0 else
  let d := (tot <<< 28) / w + 1
  if d ≤ 2 * d0 then d * 4096 + e else 0
@[inline] def devKF (rl Rp tot v e : Nat) : Nat :=
  let t := tot * 268435456; let r2 := 2 * rl
  let d0 := t / (sh28 r2 v + 1) + 1
  let v' := v - (sh28 Rp (2 * d0) + 1)
  let w := sh28 r2 v'
  if w = 0 then 0 else
  let d := t / w + 1
  if d ≤ 2 * d0 then d * 4096 + e else 0
@[csimp] theorem devK_eqF : @devK = @devKF := by
  funext rl Rp tot v e; unfold devK devKF; simp only [sh28_eq, Nat.shiftLeft_eq]
@[inline] def thT {B : Nat} (t : L4 B) : Nat := t.a.abs + t.x.abs + t.y.abs + t.z.abs
/-- allowance of a linear end at the table angle plus `θ = t`; `0`: refused; `sg`: end, else start -/
@[inline] def endK (B : Bx) (C : Ce) (n : Nat) (T : P10 (4 * BN)) (U V : P10 BU) (sg : Bool) (t : L4 BT) : Nat :=
  if (if sg then V.a.x ≤ 0 else 0 ≤ V.a.x) then 0 else
  let s := thT t
  let g := absG (gP C T U V t)
  devK C.C.rl C.C.Rp (g + errN B.b C.C n s g) (V.a.abs >>> 12 - (B.b.a1 + B.b.a2 + B.b.eY + (C.C.Rp * s) >>> 28 + C.C.k0 + 1)) (s >>> 18 + 2)

/-- `2 q` at scale `2 ^ 40` -/
@[inline] def q40 (q : P6) : P10 2638827905024 :=
  let f (a : I BT) := wk 2638827905024 (mul a (⟨8192, by decide⟩ : I 8192))
  ⟨wk _ (mul q.a (⟨8192, by decide⟩ : I 8192)), f q.b, f q.c, 0, f q.d, f q.e, f q.f, 0, 0, 0⟩
@[inline] def nz {A : Nat} (p : P10 A) : Nat := p.x.abs + p.y.abs + p.z.abs + p.xx.abs + p.xy.abs + p.yy.abs + p.xz.abs + p.yz.abs + p.zz.abs
/-- `| |l|² - 2 y·l - r² | > 2 r q`: no arc -/
@[inline] def noarc (B : Bx) (C : Ce) (S : P10 (3 * BN)) : Bool :=
  let T := S.sub (r2P C)
  let Q := (q40 B.Q).mulL 170000000000000 510000000000000 C.R
  let e := (2 * C.C.Rp * (B.b.eY + 4) + 2 * (C.C.rp * (B.b.eq + 1)) + 2 * C.C.rho * B.b.q2 + 1) >>> 16 + 65
  let P := T.sub Q; let M := T.add Q
  (0 < P.a.x && decide (nz P + e < P.a.abs)) || (M.a.x < 0 && decide (nz M + e < M.a.abs))

/-! ### Conversions -/
/-- lane `k` of the packed polynomial -/
@[inline] def ln (z k : Nat) : Int := (Num.lane z k : Int) - Num.c0
def P6.of (a : Nat) : Option P6 := do
  let z := Num.bias a
  if ln z 10 = 0 ∧ ln z 17 = 0 ∧ ln z 18 = 0 ∧ ln z 20 = 0 then
    return ⟨← of? _ (ln z 0), ← of? _ (ln z 7), ← of? _ (ln z 8), ← of? _ (ln z 14), ← of? _ (ln z 15), ← of? _ (ln z 16)⟩
  else none
def Bx.of (b : Num.Box) : Option Bx := do return ⟨b, ← P6.of b.Yx, ← P6.of b.Yy, ← P6.of b.Q⟩
def Ce.of (C : Num.Cell) : Option Ce := do
  let rc : Int := C.rl + C.rho; let h : Int := C.rho
  return ⟨C, ⟨← of? _ rc, 0, 0, ← of? _ h⟩, ← of? _ (rc * rc / 65536), ← of? _ (2 * (rc * h) / 65536), ← of? _ (h * h / 65536)⟩
def Dk.of (idx : Nat) : Option Dk := do
  let i : Int := (idx % 128 : Nat) - 64; let j : Int := (idx / 128 : Nat) - 64
  return ⟨← of? _ ((2 * i + j) * 268435456), ← of? _ (j * Num.S3), ← of? _ (Num.ptN idx * 1099511627776), Num.ptN idx⟩
/-- table of cosines and sines, scale `2 ^ 28` -/
structure Tb where
  (c s : Array (I B28))
def cosZ (tab a : Nat) : Int := (Num.entry tab a % 1073741824 : Nat) - 268435456
def sinZ (tab a : Nat) : Int := (Num.entry tab a / 1073741824 : Nat) - 268435456
def Tb.of (tab : Nat) : Tb := ⟨Array.ofFn (n := 3072) fun a => cut _ (Int64.ofInt (cosZ tab a)), Array.ofFn (n := 3072) fun a => cut _ (Int64.ofInt (sinZ tab a))⟩
end SigmaFifteen.Sx
