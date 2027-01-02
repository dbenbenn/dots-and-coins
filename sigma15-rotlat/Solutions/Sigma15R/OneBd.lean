/-! # Integers of 64 bits with a bound in the type (no Mathlib)

`I64 N`: a machine integer of absolute value at most `N`. The operations add and multiply the bounds, so that no overflow is possible; `z` is the value. -/
set_option autoImplicit false
namespace SigmaFifteen.FarR.OneB

/-- a machine integer with `|v| ≤ N` -/
structure I64 (N : Nat) where
  v : Int64
  h : v.toInt.natAbs ≤ N

namespace I64
/-- the value -/
def z {N : Nat} (x : I64 N) : Int := x.v.toInt
theorem z_le {N : Nat} (x : I64 N) : x.z.natAbs ≤ N := x.h

theorem ofInt_ok {z : Int} {N : Nat} (h : z.natAbs ≤ N) (hN : N < 9223372036854775808) : (Int64.ofInt z).toInt = z := by
  rw [Int64.toInt_ofInt]; exact Int.bmod_eq_of_le (by simp only [Int64.size]; omega) (by simp only [Int64.size]; omega)
theorem ofInt_self (x : Int64) : Int64.ofInt x.toInt = x := by simp

theorem add_ok {a b : Nat} (x : I64 a) (y : I64 b) (hN : a + b < 9223372036854775808) : (x.v + y.v).toInt = x.v.toInt + y.v.toInt := by
  have e : (x.v.toInt + y.v.toInt).natAbs ≤ a + b := by have := x.h; have := y.h; omega
  rw [← ofInt_self x.v, ← ofInt_self y.v, ← Int64.ofInt_add]; simp only [ofInt_self]; exact ofInt_ok e hN
theorem sub_ok {a b : Nat} (x : I64 a) (y : I64 b) (hN : a + b < 9223372036854775808) : (x.v - y.v).toInt = x.v.toInt - y.v.toInt := by
  have e : (x.v.toInt - y.v.toInt).natAbs ≤ a + b := by have := x.h; have := y.h; omega
  rw [← ofInt_self x.v, ← ofInt_self y.v, ← Int64.ofInt_sub]; simp only [ofInt_self]; exact ofInt_ok e hN
theorem mul_ok {a b : Nat} (x : I64 a) (y : I64 b) (hN : a * b < 9223372036854775808) : (x.v * y.v).toInt = x.v.toInt * y.v.toInt := by
  have e : (x.v.toInt * y.v.toInt).natAbs ≤ a * b := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul x.h y.h
  rw [← ofInt_self x.v, ← ofInt_self y.v, ← Int64.ofInt_mul]; simp only [ofInt_self]; exact ofInt_ok e hN

@[inline] def add {a b : Nat} (x : I64 a) (y : I64 b) (hN : a + b < 9223372036854775808 := by decide) : I64 (a + b) :=
  ⟨x.v + y.v, by rw [add_ok x y hN]; have := x.h; have := y.h; omega⟩
@[inline] def sub {a b : Nat} (x : I64 a) (y : I64 b) (hN : a + b < 9223372036854775808 := by decide) : I64 (a + b) :=
  ⟨x.v - y.v, by rw [sub_ok x y hN]; have := x.h; have := y.h; omega⟩
@[inline] def mul {a b : Nat} (x : I64 a) (y : I64 b) (hN : a * b < 9223372036854775808 := by decide) : I64 (a * b) :=
  ⟨x.v * y.v, by rw [mul_ok x y hN, Int.natAbs_mul]; exact Nat.mul_le_mul x.h y.h⟩
/-- the absolute value -/
@[inline] def ab {a : Nat} (x : I64 a) (hN : 0 + a < 9223372036854775808 := by decide) : I64 a :=
  if h : x.v < 0 then ⟨0 - x.v, by rw [show (0 - x.v).toInt = (0 : Int64).toInt - x.v.toInt from sub_ok (⟨0, by decide⟩ : I64 0) x hN]; have := x.h; have e : (0 : Int64).toInt = 0 := rfl; omega⟩ else x
/-- a value that is tested; `0` if it is too large -/
@[inline] def cut (N : Nat) (x : Int64) (lo hi : Int64) (h1 : lo.toInt = -(N : Int) := by decide) (h2 : hi.toInt = N := by decide) : I64 N :=
  if h : lo ≤ x ∧ x ≤ hi then ⟨x, by have a := Int64.le_iff_toInt_le.1 h.1; have b := Int64.le_iff_toInt_le.1 h.2; omega⟩ else ⟨0, by simp⟩
/-- minimum, maximum -/
@[inline] def mn {a : Nat} (x y : I64 a) : I64 a := if x.v < y.v then x else y
@[inline] def mx {a : Nat} (x y : I64 a) : I64 a := if x.v < y.v then y else x
/-- `x ≤ y`, `x < y` -/
@[inline] def le {a b : Nat} (x : I64 a) (y : I64 b) : Bool := decide (x.v ≤ y.v)
@[inline] def lt {a b : Nat} (x : I64 a) (y : I64 b) : Bool := decide (x.v < y.v)
/-- a tested value -/
@[inline] def cut? (N : Nat) (x : Int64) (lo hi : Int64) (h1 : lo.toInt = -(N : Int) := by decide) (h2 : hi.toInt = N := by decide) : Option (I64 N) :=
  if h : lo ≤ x ∧ x ≤ hi then some ⟨x, by have a := Int64.le_iff_toInt_le.1 h.1; have b := Int64.le_iff_toInt_le.1 h.2; omega⟩ else none
/-- from an integer, tested -/
def ofI? (N : Nat) (hN : N < 9223372036854775808) (z : Int) : Option (I64 N) :=
  if h : z.natAbs ≤ N then some ⟨Int64.ofInt z, by rw [ofInt_ok h hN]; exact h⟩ else none
/-- a constant -/
@[inline] def c (x : Int64) (N : Nat) (h : x.toInt.natAbs ≤ N := by decide) : I64 N := ⟨x, h⟩
@[inline] def wk {a : Nat} (x : I64 a) (b : Nat) (h : a ≤ b := by decide) : I64 b := ⟨x.v, Nat.le_trans x.h h⟩
/-- `0 ≤ x` -/
@[inline] def nn {a : Nat} (x : I64 a) : Bool := decide (0 ≤ x.v)

@[simp] theorem z_add {a b : Nat} (x : I64 a) (y : I64 b) (hN) : (add x y hN).z = x.z + y.z := add_ok x y hN
@[simp] theorem z_sub {a b : Nat} (x : I64 a) (y : I64 b) (hN) : (sub x y hN).z = x.z - y.z := sub_ok x y hN
@[simp] theorem z_mul {a b : Nat} (x : I64 a) (y : I64 b) (hN) : (mul x y hN).z = x.z * y.z := mul_ok x y hN
@[simp] theorem z_ab {a : Nat} (x : I64 a) (hN) : (ab x hN).z = (x.z.natAbs : Int) := by
  unfold ab z
  split
  · rename_i h
    have h := Int64.lt_iff_toInt_lt.1 h
    have e : (0 : Int64).toInt = 0 := rfl
    show (0 - x.v).toInt = _
    rw [show (0 - x.v).toInt = (0 : Int64).toInt - x.v.toInt from sub_ok (⟨0, by decide⟩ : I64 0) x hN]; rw [e] at h ⊢; omega
  · rename_i h
    have h : ¬ x.v.toInt < (0 : Int64).toInt := fun a => h (Int64.lt_iff_toInt_lt.2 a)
    have e : (0 : Int64).toInt = 0 := rfl
    rw [e] at h; omega
@[simp] theorem z_c (x : Int64) (N : Nat) (h) : (c x N h).z = x.toInt := rfl
@[simp] theorem z_wk {a : Nat} (x : I64 a) (b : Nat) (h) : (wk x b h).z = x.z := rfl
theorem nn_iff {a : Nat} (x : I64 a) : nn x = true ↔ 0 ≤ x.z := by
  unfold nn z; rw [decide_eq_true_iff, Int64.le_iff_toInt_le]; exact Iff.rfl
theorem z_mn {a : Nat} (x y : I64 a) : (mn x y).z = min x.z y.z := by
  unfold mn z; split <;> rename_i h <;> rw [Int64.lt_iff_toInt_lt] at h <;> omega
theorem z_mx {a : Nat} (x y : I64 a) : (mx x y).z = max x.z y.z := by
  unfold mx z; split <;> rename_i h <;> rw [Int64.lt_iff_toInt_lt] at h <;> omega
theorem le_iff {a b : Nat} (x : I64 a) (y : I64 b) : le x y = true ↔ x.z ≤ y.z := by
  unfold le z; rw [decide_eq_true_iff, Int64.le_iff_toInt_le]
theorem lt_iff {a b : Nat} (x : I64 a) (y : I64 b) : lt x y = true ↔ x.z < y.z := by
  unfold lt z; rw [decide_eq_true_iff, Int64.lt_iff_toInt_lt]
theorem z_ofI? {N : Nat} {hN} {z : Int} {x : I64 N} (h : ofI? N hN z = some x) : x.z = z := by
  unfold ofI? at h; split at h
  · rename_i k; obtain rfl := Option.some.inj h; exact ofInt_ok k hN
  · cases h
theorem z_cut? {N : Nat} {v lo hi : Int64} {h1 h2} {x : I64 N} (h : cut? N v lo hi h1 h2 = some x) : x.v = v := by
  unfold cut? at h; split at h
  · obtain rfl := Option.some.inj h; rfl
  · cases h
/-- division by `2 ^ 21`, rounded up -/
@[inline] def up21 {a : Nat} (x : I64 a) (b : Nat) (h : a / 2097152 + 1 ≤ b := by decide) (hb : b < 9223372036854775808 := by decide) : I64 b :=
  ⟨x.v / 2097152 + 1, by
    have e : (x.v / 2097152).toInt = x.v.toInt.tdiv 2097152 := Int64.toInt_div_of_ne_right _ _ (by decide)
    have k : (x.v / 2097152).toInt.natAbs ≤ a / 2097152 := by rw [e, Int.natAbs_tdiv]; exact Nat.div_le_div_right x.h
    have q := add_ok (⟨x.v / 2097152, k⟩ : I64 (a / 2097152)) (⟨1, by decide⟩ : I64 1) (by omega)
    have o : (1 : Int64).toInt = 1 := rfl
    simp only at q; rw [q, o]; omega⟩
theorem up21_le {a : Nat} (x : I64 a) (b : Nat) (h) (hb) : x.z ≤ 2097152 * (up21 x b h hb).z := by
  have e : (x.v / 2097152).toInt = x.v.toInt.tdiv 2097152 := Int64.toInt_div_of_ne_right _ _ (by decide)
  have k : (x.v / 2097152).toInt.natAbs ≤ a / 2097152 := by rw [e, Int.natAbs_tdiv]; exact Nat.div_le_div_right x.h
  have q := add_ok (⟨x.v / 2097152, k⟩ : I64 (a / 2097152)) (⟨1, by decide⟩ : I64 1) (by omega)
  have o : (1 : Int64).toInt = 1 := rfl
  simp only at q
  show x.v.toInt ≤ 2097152 * (x.v / 2097152 + 1).toInt
  rw [q, o, e]
  have := Int.mul_tdiv_add_tmod x.v.toInt 2097152
  have m := Int.tmod_lt_of_pos x.v.toInt (show (0 : Int) < 2097152 by decide)
  omega
/-- division by `2 ^ 12`, rounded up -/
@[inline] def up12 {a : Nat} (x : I64 a) (b : Nat) (h : a / 4096 + 1 ≤ b := by decide) (hb : b < 9223372036854775808 := by decide) : I64 b :=
  ⟨x.v / 4096 + 1, by
    have e : (x.v / 4096).toInt = x.v.toInt.tdiv 4096 := Int64.toInt_div_of_ne_right _ _ (by decide)
    have k : (x.v / 4096).toInt.natAbs ≤ a / 4096 := by rw [e, Int.natAbs_tdiv]; exact Nat.div_le_div_right x.h
    have q := add_ok (⟨x.v / 4096, k⟩ : I64 (a / 4096)) (⟨1, by decide⟩ : I64 1) (by omega)
    have o : (1 : Int64).toInt = 1 := rfl
    simp only at q; rw [q, o]; omega⟩
theorem up12_le {a : Nat} (x : I64 a) (b : Nat) (h) (hb) : x.z ≤ 4096 * (up12 x b h hb).z := by
  have e : (x.v / 4096).toInt = x.v.toInt.tdiv 4096 := Int64.toInt_div_of_ne_right _ _ (by decide)
  have k : (x.v / 4096).toInt.natAbs ≤ a / 4096 := by rw [e, Int.natAbs_tdiv]; exact Nat.div_le_div_right x.h
  have q := add_ok (⟨x.v / 4096, k⟩ : I64 (a / 4096)) (⟨1, by decide⟩ : I64 1) (by omega)
  have o : (1 : Int64).toInt = 1 := rfl
  simp only at q
  show x.v.toInt ≤ 4096 * (x.v / 4096 + 1).toInt
  rw [q, o, e]
  have := Int.mul_tdiv_add_tmod x.v.toInt 4096
  have m := Int.tmod_lt_of_pos x.v.toInt (show (0 : Int) < 4096 by decide)
  omega
end I64
end SigmaFifteen.FarR.OneB
