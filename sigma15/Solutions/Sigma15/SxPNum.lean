/-!
# Machine integers with bounds in the type
`I B`: a signed word of absolute value at most `B`. Every operation shows (by `decide`, on the bounds) that nothing overflows, so its value is that of the same operation on `ℤ`.
-/
set_option autoImplicit false
namespace SigmaFifteen.Sx

/-- largest absolute value of a word -/
abbrev W63 : Nat := 9223372036854775807
structure I (B : Nat) where
  x : Int64
  h : x.toInt.natAbs ≤ B
instance (B : Nat) : Inhabited (I B) := ⟨⟨0, by simp⟩⟩
namespace I
variable {A B C : Nat}
/-- the value -/
def v (a : I B) : Int := a.x.toInt
theorem v_le (a : I B) : a.v.natAbs ≤ B := a.h
theorem toInt_of {z : Int} (h : z.natAbs ≤ W63) : (z.bmod (2 ^ 64)) = z := by
  apply Int.bmod_eq_of_le <;> · unfold W63 at h; omega
theorem add_t {a b : Int64} (h : (a.toInt + b.toInt).natAbs ≤ W63) : (a + b).toInt = a.toInt + b.toInt := by rw [Int64.toInt_add]; exact toInt_of h
theorem sub_t {a b : Int64} (h : (a.toInt - b.toInt).natAbs ≤ W63) : (a - b).toInt = a.toInt - b.toInt := by rw [Int64.toInt_sub]; exact toInt_of h
theorem mul_t {a b : Int64} (h : (a.toInt * b.toInt).natAbs ≤ W63) : (a * b).toInt = a.toInt * b.toInt := by rw [Int64.toInt_mul]; exact toInt_of h
theorem neg_t {a : Int64} (h : a.toInt.natAbs ≤ W63) : (-a).toInt = -a.toInt := by rw [Int64.toInt_neg]; exact toInt_of (by omega)

theorem add_h (a : I A) (b : I B) (h : A + B ≤ W63) : (a.x + b.x).toInt = a.v + b.v ∧ (a.x + b.x).toInt.natAbs ≤ A + B := by
  have h1 := a.h; have h2 := b.h
  have k : (a.x.toInt + b.x.toInt).natAbs ≤ A + B := by omega
  rw [add_t (Nat.le_trans k h)]; exact ⟨rfl, k⟩
theorem sub_h (a : I A) (b : I B) (h : A + B ≤ W63) : (a.x - b.x).toInt = a.v - b.v ∧ (a.x - b.x).toInt.natAbs ≤ A + B := by
  have h1 := a.h; have h2 := b.h
  have k : (a.x.toInt - b.x.toInt).natAbs ≤ A + B := by omega
  rw [sub_t (Nat.le_trans k h)]; exact ⟨rfl, k⟩
theorem mul_h (a : I A) (b : I B) (h : A * B ≤ W63) : (a.x * b.x).toInt = a.v * b.v ∧ (a.x * b.x).toInt.natAbs ≤ A * B := by
  have k : (a.x.toInt * b.x.toInt).natAbs ≤ A * B := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul a.h b.h
  rw [mul_t (Nat.le_trans k h)]; exact ⟨rfl, k⟩
theorem neg_h (a : I A) (h : A ≤ W63) : (-a.x).toInt = -a.v ∧ (-a.x).toInt.natAbs ≤ A := by
  rw [neg_t (Nat.le_trans a.h h)]; exact ⟨rfl, by have := a.h; omega⟩
@[inline] def add (a : I A) (b : I B) (h : A + B ≤ W63 := by decide) : I (A + B) := ⟨a.x + b.x, (add_h a b h).2⟩
@[inline] def sub (a : I A) (b : I B) (h : A + B ≤ W63 := by decide) : I (A + B) := ⟨a.x - b.x, (sub_h a b h).2⟩
@[inline] def mul (a : I A) (b : I B) (h : A * B ≤ W63 := by decide) : I (A * B) := ⟨a.x * b.x, (mul_h a b h).2⟩
@[inline] def neg (a : I A) (h : A ≤ W63 := by decide) : I A := ⟨-a.x, (neg_h a h).2⟩
/-- a larger bound -/
@[inline] def wk (C : Nat) (a : I A) (h : A ≤ C := by decide) : I C := ⟨a.x, Nat.le_trans a.h h⟩
theorem v_add (a : I A) (b : I B) (h) : (add a b h).v = a.v + b.v := (add_h a b h).1
theorem v_sub (a : I A) (b : I B) (h) : (sub a b h).v = a.v - b.v := (sub_h a b h).1
theorem v_mul (a : I A) (b : I B) (h) : (mul a b h).v = a.v * b.v := (mul_h a b h).1
theorem v_neg (a : I A) (h) : (neg a h).v = -a.v := (neg_h a h).1
theorem v_wk (a : I A) (h) : (wk C a h).v = a.v := rfl

theorem shr_t (x : Int64) (k : Nat) (hk : k < 64) : (x >>> Int64.ofNat k).toInt = x.toInt / 2 ^ k := by
  have e : ((Int64.ofNat k).toBitVec.smod 64).toNat = k := by
    have : k ∈ List.range 64 := List.mem_range.2 hk
    revert this; clear hk; revert k; decide
  rw [← Int64.toInt_toBitVec, Int64.toBitVec_shiftRight, BitVec.sshiftRight_eq', e, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]; rfl
theorem div_le (z : Int) (A B k : Nat) (h : z.natAbs ≤ A) (hB : A / 2 ^ k + 1 ≤ B) : (z / 2 ^ k).natAbs ≤ B := by
  have hp : (0 : Int) < 2 ^ k := Int.pow_pos (by decide)
  have h1 : z / 2 ^ k ≤ ((A / 2 ^ k : Nat) : Int) := by
    rw [Int.natCast_ediv]; push_cast; exact Int.ediv_le_ediv hp (by omega)
  have h2 : -(((A / 2 ^ k : Nat) : Int) + 1) ≤ z / 2 ^ k := by
    rw [Int.le_ediv_iff_mul_le hp]
    have h3 : (A : Int) < (((A / 2 ^ k : Nat) : Int) + 1) * 2 ^ k := by
      have := Nat.lt_div_mul_add (a := A) (Nat.two_pow_pos k)
      rw [Int.add_mul, Int.one_mul]; exact_mod_cast this
    rw [Int.neg_mul]; omega
  omega
/-- `a / 2 ^ k`, rounded down -/
@[inline] def shr (k : Nat) (a : I A) (h : k < 64 := by decide) : I (A / 2 ^ k + 1) := ⟨a.x >>> Int64.ofNat k, by rw [shr_t _ _ h]; exact div_le _ _ _ _ a.h (Nat.le_refl _)⟩
theorem v_shr (k : Nat) (a : I A) (h) : (shr k a h).v = a.v / 2 ^ k := shr_t _ _ h

/-- the bounds of a product `a b / 2 ^ 28` -/
abbrev MOK (A B M : Nat) : Prop := ((A / 2 ^ 28 + 1) * B + B + 1 ≤ M ∧ 2 ^ 28 * B ≤ W63) ∧ (A / 2 ^ 28 + 1) * 2 ^ 28 ≤ W63 ∧ M ≤ W63
theorem mod_abs (x : Int) : (x % 2 ^ 28).natAbs ≤ 2 ^ 28 := by omega
theorem p28 : (2 ^ 28 : Int).natAbs ≤ 2 ^ 28 := by omega
theorem m_h (a : I A) (b : I B) (h : (((A / 2 ^ 28 + 1) * B + B + 1 ≤ C ∧ 2 ^ 28 * B ≤ W63) ∧ (A / 2 ^ 28 + 1) * 2 ^ 28 ≤ W63 ∧ C ≤ W63)) :
    ((a.x >>> 28) * b.x + ((a.x - (a.x >>> 28) * 268435456) * b.x) >>> 28).toInt = a.v * b.v / 2 ^ 28 ∧
    ((a.x >>> 28) * b.x + ((a.x - (a.x >>> 28) * 268435456) * b.x) >>> 28).toInt.natAbs ≤ C := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have ha := a.h; have hb := b.h
  unfold v
  generalize a.x = x at *; generalize b.x = y at *
  have e28 : (28 : Int64) = Int64.ofNat 28 := rfl
  have q1 : (x >>> 28).toInt = x.toInt / 2 ^ 28 := by rw [e28]; exact shr_t _ _ (by decide)
  have q2 := div_le x.toInt A (A / 2 ^ 28 + 1) 28 ha (Nat.le_refl _)
  have c1 : (268435456 : Int64).toInt = 2 ^ 28 := rfl
  have m1 : (x.toInt / 2 ^ 28 * y.toInt).natAbs ≤ (A / 2 ^ 28 + 1) * B := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul q2 hb
  have p1 : ((x >>> 28) * y).toInt = x.toInt / 2 ^ 28 * y.toInt := by rw [mul_t (by rw [q1]; omega), q1]
  have m2 : (x.toInt / 2 ^ 28 * 2 ^ 28).natAbs ≤ (A / 2 ^ 28 + 1) * 2 ^ 28 := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul q2 p28
  have p2 : ((x >>> 28) * 268435456).toInt = x.toInt / 2 ^ 28 * 2 ^ 28 := by rw [mul_t (by rw [q1, c1]; omega), q1, c1]
  have em := Int.emod_add_mul_ediv x.toInt (2 ^ 28)
  have r0 := Int.emod_nonneg x.toInt (show (2 ^ 28 : Int) ≠ 0 by decide)
  have r1 := Int.emod_lt_of_pos x.toInt (show (0 : Int) < 2 ^ 28 by decide)
  have es : x.toInt - x.toInt / 2 ^ 28 * 2 ^ 28 = x.toInt % 2 ^ 28 := by omega
  have p3 : (x - (x >>> 28) * 268435456).toInt = x.toInt % 2 ^ 28 := by rw [sub_t (by rw [p2, es]; unfold W63; omega), p2, es]
  have r2 := mod_abs x.toInt
  have m3 : (x.toInt % 2 ^ 28 * y.toInt).natAbs ≤ 2 ^ 28 * B := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul r2 hb
  have p4 : ((x - (x >>> 28) * 268435456) * y).toInt = x.toInt % 2 ^ 28 * y.toInt := by rw [mul_t (by rw [p3]; omega), p3]
  have p5 : (((x - (x >>> 28) * 268435456) * y) >>> 28).toInt = x.toInt % 2 ^ 28 * y.toInt / 2 ^ 28 := by rw [e28, shr_t _ _ (by decide), ← e28, p4]
  have m4 := div_le _ (2 ^ 28 * B) (B + 1) 28 m3 (by omega)
  have key : x.toInt * y.toInt / 2 ^ 28 = x.toInt / 2 ^ 28 * y.toInt + x.toInt % 2 ^ 28 * y.toInt / 2 ^ 28 := by
    have : x.toInt * y.toInt = x.toInt % 2 ^ 28 * y.toInt + (x.toInt / 2 ^ 28 * y.toInt) * 2 ^ 28 := by
      have e2 : x.toInt = x.toInt % 2 ^ 28 + x.toInt / 2 ^ 28 * 2 ^ 28 := by omega
      calc x.toInt * y.toInt = (x.toInt % 2 ^ 28 + x.toInt / 2 ^ 28 * 2 ^ 28) * y.toInt := by rw [← e2]
        _ = _ := by rw [Int.add_mul, Int.mul_right_comm]
    rw [this, Int.add_mul_ediv_right _ _ (by decide), Int.add_comm]
  have b1 : (x.toInt / 2 ^ 28 * y.toInt + x.toInt % 2 ^ 28 * y.toInt / 2 ^ 28).natAbs ≤ C :=
    Nat.le_trans (Int.natAbs_add_le _ _) (Nat.le_trans (Nat.add_le_add m1 m4) h1)
  rw [add_t (by rw [p1, p5]; exact Nat.le_trans b1 h4), p1, p5, key]
  exact ⟨rfl, b1⟩
/-- `a b / 2 ^ 28`, rounded down; the product need not fit into a word -/
@[inline] def m (M : Nat) (a : I A) (b : I B) (h : MOK A B M := by decide) : I M :=
  ⟨(a.x >>> 28) * b.x + ((a.x - (a.x >>> 28) * 268435456) * b.x) >>> 28, (m_h a b h).2⟩
theorem v_m (M : Nat) (a : I A) (b : I B) (h) : (m M a b h).v = a.v * b.v / 2 ^ 28 := (m_h a b h).1

theorem of_h {z : Int} (h : z.natAbs ≤ B) (hB : B ≤ W63) : (Int64.ofInt z).toInt = z := by rw [Int64.toInt_ofInt]; exact toInt_of (Nat.le_trans h hB)
/-- a number, if it is small enough -/
@[inline] def of? (B : Nat) (z : Int) (h : B ≤ W63 := by decide) : Option (I B) := if k : z.natAbs ≤ B then some ⟨Int64.ofInt z, by rw [of_h k h]; exact k⟩ else none
theorem of?_v {z : Int} {h} {a : I B} (e : of? B z h = some a) : a.v = z := by
  unfold of? at e; split at e
  · next k => cases e; exact of_h k h
  · cases e
/-- a word, if it is small enough (else `0`) -/
@[inline] def cut (B : Nat) (x : Int64) : I B := if k : x.toInt.natAbs ≤ B then ⟨x, k⟩ else ⟨0, by simp⟩
instance : Zero (I B) := ⟨⟨0, by simp⟩⟩
theorem v_zero : (0 : I B).v = 0 := rfl
/-- the absolute value -/
@[inline] def abs (a : I A) : Nat := (if a.x < 0 then -a.x else a.x).toUInt64.toNat
theorem abs_eq (a : I A) (h : A ≤ W63) : a.abs = a.v.natAbs := by
  have ha := Nat.le_trans a.h h
  have c : ∀ x : Int64, 0 ≤ x.toInt → x.toUInt64.toNat = x.toInt.toNat := fun x hx => by
    have : x.toInt = x.toBitVec.toInt := rfl
    rw [this] at hx ⊢
    have e : x.toUInt64.toNat = x.toBitVec.toNat := rfl
    rw [e]
    have := x.toBitVec.isLt
    rw [BitVec.toInt_eq_toNat_cond] at hx ⊢
    split at hx <;> rename_i k
    · rw [if_pos k]; omega
    · rw [if_neg k]; omega
  unfold abs v
  split
  · next k =>
    rw [Int64.lt_iff_toInt_lt] at k
    have k : a.x.toInt < 0 := k
    have e := neg_t (a := a.x) ha
    rw [c _ (by rw [e]; omega), e]; omega
  · next k =>
    rw [Int64.lt_iff_toInt_lt] at k
    have k : ¬ a.x.toInt < 0 := k
    rw [c _ (by omega)]; omega
end I
end SigmaFifteen.Sx
