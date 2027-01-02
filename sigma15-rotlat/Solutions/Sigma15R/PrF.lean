import Solutions.Sigma15R.OneBd
import Solutions.Sigma15.SxPNum
/-! # Affine forms with a remainder, 64-bit integers (program, no Mathlib)

`TM`: `c + l0 t0 + l1 t1 + l2 t2 + l3 t3 ± r` on the cube `[-1,1]^4`, all numbers in units `2^-26`, absolute values at most `2^30`; `ok = false`: no information.
Soundness: `PrG.lean`. -/
set_option autoImplicit false
namespace SigmaFifteen.FarR.Pair
open SigmaFifteen.FarR.OneB (I64)
open SigmaFifteen.FarR.OneB.I64

/-- `x / 2 ^ k`, rounded down -/
@[inline] def shr {a : Nat} (k : Nat) (x : I64 a) (h : k < 64 := by decide) : I64 (a / 2 ^ k + 1) :=
  ⟨x.v >>> Int64.ofNat k, by rw [Sx.I.shr_t _ _ h]; exact Sx.I.div_le _ _ _ _ x.h (Nat.le_refl _)⟩
theorem z_shr {a : Nat} (k : Nat) (x : I64 a) (h) : (shr k x h).z = x.z / 2 ^ k := Sx.I.shr_t _ _ h
/-- division, rounded toward 0; the divisor is positive -/
@[inline] def dv {a b : Nat} (x : I64 a) (y : I64 b) (hy : (1 : Int64) ≤ y.v) : I64 a :=
  ⟨x.v / y.v, by
    have h1 := Int64.le_iff_toInt_le.1 hy
    have e1 : (1 : Int64).toInt = 1 := rfl
    rw [Int64.toInt_div_of_ne_right _ _ (by intro e; rw [e] at h1; revert h1; decide), Int.natAbs_tdiv]; exact Nat.le_trans (Nat.div_le_self _ _) x.h⟩
theorem z_dv {a b : Nat} (x : I64 a) (y : I64 b) (hy) : (dv x y hy).z = x.z.tdiv y.z := by
  have h1 := Int64.le_iff_toInt_le.1 hy
  exact Int64.toInt_div_of_ne_right _ _ (by intro e; rw [e] at h1; revert h1; decide)
theorem one_le_z {b : Nat} (y : I64 b) (hy : (1 : Int64) ≤ y.v) : 1 ≤ y.z := Int64.le_iff_toInt_le.1 hy

abbrev BB : Nat := 1073741824
abbrev SS : Nat := 67108864
structure TM where
  c : I64 BB
  l0 : I64 BB
  l1 : I64 BB
  l2 : I64 BB
  l3 : I64 BB
  r : I64 BB
  ok : Bool
namespace TM
@[inline] def zz : I64 BB := ⟨0, by decide⟩
def bad : TM := ⟨zz, zz, zz, zz, zz, zz, false⟩
@[inline] def fit (x : Int64) : Bool := decide (-1073741824 ≤ x) && decide (x ≤ 1073741824)
theorem fit_h {x : Int64} (h : fit x = true) : x.toInt.natAbs ≤ BB := by
  unfold fit at h; rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, Int64.le_iff_toInt_le, Int64.le_iff_toInt_le] at h
  have e1 : (-1073741824 : Int64).toInt = -1073741824 := by decide
  have e2 : (1073741824 : Int64).toInt = 1073741824 := by decide
  rw [e1, e2] at h; unfold BB; omega
/-- all six numbers must be small enough -/
@[inline] def mk6 {a b0 b1 b2 b3 e : Nat} (ok : Bool) (c : I64 a) (l0 : I64 b0) (l1 : I64 b1) (l2 : I64 b2) (l3 : I64 b3) (r : I64 e) : TM :=
  if h : fit c.v = true ∧ fit l0.v = true ∧ fit l1.v = true ∧ fit l2.v = true ∧ fit l3.v = true ∧ fit r.v = true then
    ⟨⟨c.v, fit_h h.1⟩, ⟨l0.v, fit_h h.2.1⟩, ⟨l1.v, fit_h h.2.2.1⟩, ⟨l2.v, fit_h h.2.2.2.1⟩, ⟨l3.v, fit_h h.2.2.2.2.1⟩, ⟨r.v, fit_h h.2.2.2.2.2⟩, ok⟩
  else bad
theorem mk6_ok {a b0 b1 b2 b3 e : Nat} {ok : Bool} {c : I64 a} {l0 : I64 b0} {l1 : I64 b1} {l2 : I64 b2} {l3 : I64 b3} {r : I64 e}
    (h : (mk6 ok c l0 l1 l2 l3 r).ok = true) : ok = true ∧ (mk6 ok c l0 l1 l2 l3 r).c.z = c.z ∧ (mk6 ok c l0 l1 l2 l3 r).l0.z = l0.z ∧ (mk6 ok c l0 l1 l2 l3 r).l1.z = l1.z ∧
      (mk6 ok c l0 l1 l2 l3 r).l2.z = l2.z ∧ (mk6 ok c l0 l1 l2 l3 r).l3.z = l3.z ∧ (mk6 ok c l0 l1 l2 l3 r).r.z = r.z := by
  unfold mk6 at h ⊢
  split at h
  · rename_i k; rw [dif_pos k]; exact ⟨h, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · cases h

/-- the sum of the absolute values of the coefficients, with the remainder -/
@[inline] def L (a : TM) : I64 5368709120 := (((ab a.l0).add (ab a.l1)).add ((ab a.l2).add (ab a.l3))).add (ab a.r)
/-- largest and smallest value -/
@[inline] def hi (a : TM) : I64 6442450944 := a.c.add a.L
@[inline] def lo (a : TM) : I64 6442450944 := a.c.sub a.L
/-- the spread, tested to be at most `2^31` -/
@[inline] def L31 (a : TM) : I64 2147483648 := let x := a.L; if h : x.v ≤ 2147483648 ∧ 0 ≤ x.v then ⟨x.v, by
  have h1 := Int64.le_iff_toInt_le.1 h.1; have h2 := Int64.le_iff_toInt_le.1 h.2
  have e1 : (2147483648 : Int64).toInt = 2147483648 := by decide
  have e2 : (0 : Int64).toInt = 0 := rfl
  rw [e1] at h1; rw [e2] at h2; omega⟩ else ⟨2147483648, by decide⟩
@[inline] def okL (a : TM) : Bool := a.ok && decide (a.L.v ≤ 2147483648)

@[inline] def cst (x : I64 BB) : TM := ⟨x, zz, zz, zz, zz, zz, true⟩
@[inline] def add (a b : TM) : TM := mk6 (a.ok && b.ok) (a.c.add b.c) (a.l0.add b.l0) (a.l1.add b.l1) (a.l2.add b.l2) (a.l3.add b.l3) (a.r.add b.r)
@[inline] def sub (a b : TM) : TM := mk6 (a.ok && b.ok) (a.c.sub b.c) (a.l0.sub b.l0) (a.l1.sub b.l1) (a.l2.sub b.l2) (a.l3.sub b.l3) (a.r.add b.r)
@[inline] def addc (a : TM) (k : I64 BB) : TM := mk6 a.ok (a.c.add k) a.l0 a.l1 a.l2 a.l3 a.r
@[inline] def nw (x : I64 BB) : I64 BB := ⟨(I64.sub (⟨0, by decide⟩ : I64 0) x).v, by have := (I64.sub (⟨0, by decide⟩ : I64 0) x).h; omega⟩
@[inline] def neg (a : TM) : TM := ⟨nw a.c, nw a.l0, nw a.l1, nw a.l2, nw a.l3, a.r, a.ok⟩
/-- times a small whole number -/
@[inline] def muli (a : TM) (k : I64 8) : TM := mk6 a.ok (a.c.mul k) (a.l0.mul k) (a.l1.mul k) (a.l2.mul k) (a.l3.mul k) (a.r.mul (ab k))
/-- times `k / 2 ^ s` -/
@[inline] def mulk (s : Nat) (a : TM) (k : I64 2147483648) (hs : s < 64 := by decide) : TM :=
  mk6 a.ok (shr s (a.c.mul k) hs) (shr s (a.l0.mul k) hs) (shr s (a.l1.mul k) hs) (shr s (a.l2.mul k) hs) (shr s (a.l3.mul k) hs)
    (I64.add (shr s (a.r.mul (ab k)) hs) (⟨6, by decide⟩ : I64 6) (by
      have : BB * 2147483648 / 2 ^ s ≤ BB * 2147483648 := Nat.div_le_self _ _
      have e : BB * 2147483648 = 2305843009213693952 := by decide
      omega))
/-- the product -/
@[inline] def mul (a b : TM) : TM :=
  mk6 (a.okL && b.okL) (shr 26 (a.c.mul b.c)) (shr 26 ((a.c.mul b.l0).add (b.c.mul a.l0))) (shr 26 ((a.c.mul b.l1).add (b.c.mul a.l1)))
    (shr 26 ((a.c.mul b.l2).add (b.c.mul a.l2))) (shr 26 ((a.c.mul b.l3).add (b.c.mul a.l3)))
    ((shr 26 ((((ab a.c).mul b.r).add ((ab b.c).mul a.r)).add (a.L31.mul b.L31))).add (⟨6, by decide⟩ : I64 6))
/-- the square -/
@[inline] def sqr (a : TM) : TM :=
  let q := a.L31.mul a.L31
  mk6 a.okL (shr 27 (((a.c.mul a.c).add (a.c.mul a.c)).add q)) (shr 25 (a.c.mul a.l0)) (shr 25 (a.c.mul a.l1)) (shr 25 (a.c.mul a.l2)) (shr 25 (a.c.mul a.l3))
    (((shr 25 ((ab a.c).mul a.r)).add (shr 27 q)).add (⟨7, by decide⟩ : I64 7))
@[inline] def cutB (x : Int64) : I64 BB := if h : fit x = true then ⟨x, fit_h h⟩ else zz
/-- a value that should be small; tested later -/
@[inline] def cap {a : Nat} (x : I64 a) : I64 72057594037927936 := I64.cut 72057594037927936 x.v (-72057594037927936) 72057594037927936
abbrev S1 : I64 SS := ⟨67108864, by decide⟩
/-- the quotient; the divisor must be positive on the cube -/
@[inline] def div (a b : TM) : TM :=
  let m := b.lo
  if hm : (1 : Int64) ≤ m.v ∧ (1 : Int64) ≤ b.c.v then
    let q := cutB (dv (a.c.mul S1) b.c hm.2).v
    let q0 := cutB (dv ((a.l0.mul S1).sub (q.mul b.l0)) b.c hm.2).v
    let q1 := cutB (dv ((a.l1.mul S1).sub (q.mul b.l1)) b.c hm.2).v
    let q2 := cutB (dv ((a.l2.mul S1).sub (q.mul b.l2)) b.c hm.2).v
    let q3 := cutB (dv ((a.l3.mul S1).sub (q.mul b.l3)) b.c hm.2).v
    let Q : TM := ⟨q, q0, q1, q2, q3, zz, true⟩
    let e := ab ((a.c.mul S1).sub (q.mul b.c))
    let e0 := ab ((a.l0.mul S1).sub ((q.mul b.l0).add (q0.mul b.c)))
    let e1 := ab ((a.l1.mul S1).sub ((q.mul b.l1).add (q1.mul b.c)))
    let e2 := ab ((a.l2.mul S1).sub ((q.mul b.l2).add (q2.mul b.c)))
    let e3 := ab ((a.l3.mul S1).sub ((q.mul b.l3).add (q3.mul b.c)))
    let w := cap e; let w0 := cap e0; let w1 := cap e1; let w2 := cap e2; let w3 := cap e3
    let E := (((w.add w0).add (w1.add w2)).add (w3.add (a.r.mul S1)))
    let F := ((ab q).mul b.r).add (Q.L31.mul b.L31)
    mk6 (a.ok && b.okL && Q.okL && (w.v == e.v && w0.v == e0.v && w1.v == e1.v && w2.v == e2.v && w3.v == e3.v)) q q0 q1 q2 q3 ((dv (E.add F) m hm.1).add (⟨1, by decide⟩ : I64 1))
  else bad
end TM
end SigmaFifteen.FarR.Pair
