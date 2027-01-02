import Solutions.Sigma14.PartB4
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Zify
/-! Part B7: the digits of the products of the coefficient words with the trigonometric words. -/
namespace SigmaFourteen.PartB
open Finset

abbrev XX : ℕ := 2 ^ 128
abbrev bM : ℤ := 2 ^ 24
abbrev cM : ℤ := 2 ^ 29 + 2 ^ 26
abbrev tT : ℤ := 2 ^ 50
abbrev cT : ℤ := 2 ^ 55
abbrev TB : ℕ := 2 ^ 55 + 2 ^ 52

theorem land_mask (x k : ℕ) : Nat.land x (2 ^ k - 1) = x % 2 ^ k := Nat.and_two_pow_sub_one_eq_mod x k
theorem dig_eq (z s : ℕ) : dig z (128 * s) = z / XX ^ s % XX := by
  unfold dig M128 XX
  rw [show ((nat_lit 0xffffffffffffffffffffffffffffffff : ℕ)) = 2 ^ 128 - 1 by norm_num, land_mask]
  change (z >>> (128 * s)) % _ = _
  rw [Nat.shiftRight_eq_div_pow, pow_mul]

/-- lanes of a coefficient word -/
def wl (M : ℕ → ℤ) (i : ℕ) : ℤ := if i < 33 then M i + bM else if i = 33 then cM - ∑ m ∈ range 33, (M m + bM) else bM
/-- lanes of a trigonometric word -/
def tl (t : ℕ → ℤ) (i : ℕ) : ℤ := if i < 33 then t i + tT else if i = 33 then tT else cT - ∑ m ∈ range 33, t m

/-- packed word of `n` lanes with basis `X` -/
def pkg (X n : ℕ) (q : ℕ → ℕ) : ℕ := ∑ i ∈ range n, q i * X ^ i
abbrev pk (q : ℕ → ℕ) : ℕ := pkg XX 35 q

/-- `w` is the word of the coefficients `M` -/
def WOK (w : ℕ) (M : ℕ → ℤ) : Prop := ∃ q : ℕ → ℕ, (∀ i < 35, (q i : ℤ) = wl M i) ∧ w = pk q
/-- `TV` contains the table rows `t f`, `f < 4` -/
def TOK (TV : ℕ) (t : ℕ → ℕ → ℤ) : Prop := ∃ b : ℕ → ℕ, (∀ f < 4, ∀ i < 35, (b (35 * f + 34 - i) : ℤ) = tl (t f) i) ∧ (∀ j < 140, b j ≤ TB) ∧
  ∃ K, 140 ≤ K ∧ TV = ∑ j ∈ range K, b j * XX ^ j

/-- inner product of the coefficients and the table row -/
def ip (M t : ℕ → ℤ) : ℤ := ∑ m ∈ range 33, M m * t m

theorem K0_eq : (K0 : ℤ) = tT * cM + bM * cT := by unfold K0; norm_num
theorem K1_eq : (K1 : ℤ) = 2 ^ 57 * (34 * tT + cT) := by unfold K1; norm_num

theorem sum35 (f : ℕ → ℤ) : ∑ i ∈ range 35, f i = ∑ m ∈ range 33, f m + f 33 + f 34 := by
  rw [sum_range_succ, sum_range_succ]

theorem wl_tl (M t : ℕ → ℤ) : ∑ i ∈ range 35, wl M i * tl t i = K0 + ip M t := by
  rw [sum35, K0_eq]
  have h : ∑ m ∈ range 33, wl M m * tl t m = ∑ m ∈ range 33, (M m * t m + tT * M m + bM * t m + bM * tT) :=
    sum_congr rfl fun m hm => by
      have := mem_range.1 hm
      simp only [wl, tl, if_pos this]; ring
  rw [h]
  simp only [wl, tl, ip, sum_add_distrib, ← mul_sum, sum_const, card_range]
  norm_num
  ring

theorem tl_sum (t : ℕ → ℤ) : ∑ i ∈ range 35, tl t i = 34 * tT + cT := by
  rw [sum35]
  have h : ∑ m ∈ range 33, tl t m = ∑ m ∈ range 33, (t m + tT) := sum_congr rfl fun m hm => by
    simp only [tl, if_pos (mem_range.1 hm)]
  rw [h, sum_add_distrib]
  simp only [tl, sum_const, card_range]; norm_num; ring

theorem wl_sum (M : ℕ → ℤ) : ∑ i ∈ range 35, wl M i = cM + bM := by
  rw [sum35]
  have h : ∑ m ∈ range 33, wl M m = ∑ m ∈ range 33, (M m + bM) := sum_congr rfl fun m hm => by
    simp only [wl, if_pos (mem_range.1 hm)]
  rw [h]; simp [wl]

theorem dig_pk {TV : ℕ} {t : ℕ → ℕ → ℤ} (h : TOK TV t) (q : ℕ → ℕ) {f : ℕ} (hf : f < 4)
    (hq : ∑ i ∈ range 35, q i ≤ 2 ^ 43 * (2 ^ 29 + 2 ^ 26 + 2 ^ 24)) :
    (dig (pk q * TV) (128 * (35 * f + 34)) : ℤ) = ∑ i ∈ range 35, (q i : ℤ) * tl (t f) i := by
  obtain ⟨b, h1, h2, K, hK, rfl⟩ := h
  rw [dig_eq, pk, pkg, digit_mul (by norm_num) q b 35 K (35 * f + 34) _ TB (by omega) (by omega) hq (fun j hj => h2 j (by omega)) (by norm_num)]
  push_cast
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  rw [if_pos (by omega), h1 f hf i hi]

theorem pk_add {X n : ℕ} (p q : ℕ → ℕ) : pkg X n p + pkg X n q = pkg X n (fun i => p i + q i) := by
  simp only [pkg, ← sum_add_distrib, add_mul]
theorem pk_mul {X n : ℕ} (a : ℕ) (q : ℕ → ℕ) : a * pkg X n q = pkg X n (fun i => a * q i) := by
  simp only [pkg, mul_sum, mul_assoc]
theorem pk_sub {X n : ℕ} (p q : ℕ → ℕ) (h : ∀ i < n, q i ≤ p i) : pkg X n p - pkg X n q = pkg X n (fun i => p i - q i) := by
  refine Nat.sub_eq_of_eq_add ?_
  rw [pk_add]
  exact sum_congr rfl fun i hi => by simp only [Nat.sub_add_cancel (h i (mem_range.1 hi))]
theorem ZW_eq : ZW = pk (fun _ => 2 ^ 57) := by
  unfold pk pkg ZW M128 XX
  decide +kernel

/-- values of the four corners at the table row `f` -/
def cv (M : ℕ → ℕ → ℤ) (t : ℕ → ℕ → ℤ) (f s : ℕ) : ℤ := ip (M s) (t f)
/-- bilinear combination and its differences -/
def b0 (v : ℕ → ℤ) (a a' b b' : ℤ) : ℤ := b' * (a' * v 0 + a * v 1) + b * (a' * v 2 + a * v 3)
def bx (v : ℕ → ℤ) (b b' : ℤ) : ℤ := b' * (v 1 - v 0) + b * (v 3 - v 2)
def by' (v : ℕ → ℤ) (a a' : ℤ) : ℤ := a' * (v 2 - v 0) + a * (v 3 - v 1)
def bd (v : ℕ → ℤ) : ℤ := v 0 + v 3 - v 1 - v 2

theorem lane_sum {M : ℕ → ℤ} {q : ℕ → ℕ} (hq : ∀ i < 35, (q i : ℤ) = wl M i) : ∑ i ∈ range 35, q i = 2 ^ 29 + 2 ^ 26 + 2 ^ 24 := by
  have := wl_sum M
  rw [← sum_congr rfl fun i hi => hq i (mem_range.1 hi)] at this
  zify; rw [this]

theorem lin_tl {t : ℕ → ℤ} {q : ℕ → ℕ} {M : ℕ → ℤ} (hq : ∀ i < 35, (q i : ℤ) = wl M i) :
    ∑ i ∈ range 35, (q i : ℤ) * tl t i = K0 + ip M t := by
  rw [← wl_tl]; exact sum_congr rfl fun i hi => by rw [hq i (mem_range.1 hi)]

theorem lane_le {q : ℕ → ℕ} {C : ℕ} (h : ∑ i ∈ range 35, q i = C) {i : ℕ} (hi : i < 35) : q i ≤ C :=
  h ▸ single_le_sum (fun j _ => Nat.zero_le (q j)) (mem_range.2 hi)

/-- the digits of a biased difference of two words `p - q` with small lanes -/
theorem dig_diff {TV : ℕ} {t : ℕ → ℕ → ℤ} (hT : TOK TV t) (p q : ℕ → ℕ) {f : ℕ} (hf : f < 4) {A B : ℤ}
    (hp1 : ∑ i ∈ range 35, p i ≤ 2 ^ 55) (hq1 : ∑ i ∈ range 35, q i ≤ 2 ^ 55)
    (hp : ∑ i ∈ range 35, (p i : ℤ) * tl (t f) i = A) (hq : ∑ i ∈ range 35, (q i : ℤ) * tl (t f) i = B) :
    (dig ((pk p + ZW - pk q) * TV) (128 * (35 * f + 34)) : ℤ) = K1 + (A - B) := by
  have hle : ∀ i < 35, q i ≤ p i + 2 ^ 57 := fun i hi => by
    have : q i ≤ ∑ i ∈ range 35, q i := single_le_sum (fun j _ => Nat.zero_le (q j)) (mem_range.2 hi)
    omega
  rw [ZW_eq, pk_add, pk_sub _ _ hle, dig_pk hT _ hf]
  · rw [K1_eq, ← tl_sum (t f), mul_sum, ← hp, ← hq, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [Nat.cast_sub (hle i (mem_range.1 hi))]; push_cast; ring
  · calc ∑ i ∈ range 35, (p i + 2 ^ 57 - q i) ≤ ∑ i ∈ range 35, (p i + 2 ^ 57) := sum_le_sum fun i _ => Nat.sub_le _ _
      _ ≤ _ := by rw [sum_add_distrib]; simp only [sum_const, card_range, smul_eq_mul]; omega

theorem two (u v : ℕ) (p q : ℕ → ℕ) (h : u + v ≤ 2965820) (hp : ∑ i ∈ range 35, p i = 2 ^ 29 + 2 ^ 26 + 2 ^ 24)
    (hq : ∑ i ∈ range 35, q i = 2 ^ 29 + 2 ^ 26 + 2 ^ 24) : ∑ i ∈ range 35, (u * p i + v * q i) ≤ 2 ^ 55 := by
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hp, hq]; omega
theorem twoz {T : ℕ → ℤ} (u v : ℕ) (p q : ℕ → ℕ) (A B : ℤ) (hp : ∑ i ∈ range 35, (p i : ℤ) * T i = K0 + A)
    (hq : ∑ i ∈ range 35, (q i : ℤ) * T i = K0 + B) :
    ∑ i ∈ range 35, ((u * p i + v * q i : ℕ) : ℤ) * T i = (u + v) * K0 + (u * A + v * B) := by
  have : ∀ i ∈ range 35, ((u * p i + v * q i : ℕ) : ℤ) * T i = u * ((p i : ℤ) * T i) + v * ((q i : ℤ) * T i) :=
    fun i _ => by push_cast; ring
  rw [sum_congr rfl this, sum_add_distrib, ← mul_sum, ← mul_sum, hp, hq]; ring

theorem comb_dig0 {q0 q1 q2 q3 : ℕ → ℕ} {TV : ℕ} {M : ℕ → ℕ → ℤ} {t : ℕ → ℕ → ℤ}
    (e0 : ∀ i < 35, (q0 i : ℤ) = wl (M 0) i) (e1 : ∀ i < 35, (q1 i : ℤ) = wl (M 1) i)
    (e2 : ∀ i < 35, (q2 i : ℤ) = wl (M 2) i) (e3 : ∀ i < 35, (q3 i : ℤ) = wl (M 3) i) (hT : TOK TV t)
    {a a' b b' : ℕ} (hx : a + a' ≤ 2965820) (hy : b + b' ≤ 2965820) {f : ℕ} (hf : f < 4) :
    (dig ((a' * (b' * pk q0 + b * pk q2) + a * (b' * pk q1 + b * pk q3)) * TV) (128 * (35 * f + 34)) : ℤ)
      = (a + a') * (b + b') * K0 + b0 (cv M t f) a a' b b' ∧
    (dig (((b' * pk q1 + b * pk q3) + ZW - (b' * pk q0 + b * pk q2)) * TV) (128 * (35 * f + 34)) : ℤ) = K1 + bx (cv M t f) b b' ∧
    (dig (((a' * pk q2 + a * pk q3) + ZW - (a' * pk q0 + a * pk q1)) * TV) (128 * (35 * f + 34)) : ℤ) = K1 + by' (cv M t f) a a' ∧
    (dig ((pk q0 + pk q3 + ZW - (pk q1 + pk q2)) * TV) (128 * (35 * f + 34)) : ℤ) = K1 + bd (cv M t f) := by
  have s0 := lane_sum e0; have s1 := lane_sum e1; have s2 := lane_sum e2; have s3 := lane_sum e3
  have l0 := lin_tl (t := t f) e0; have l1 := lin_tl (t := t f) e1; have l2 := lin_tl (t := t f) e2; have l3 := lin_tl (t := t f) e3
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [pk_mul, pk_add]
    rw [dig_pk hT _ hf]
    · have : ∀ i ∈ range 35, ((a' * (b' * q0 i + b * q2 i) + a * (b' * q1 i + b * q3 i) : ℕ) : ℤ) * tl (t f) i
          = a' * (b' * ((q0 i : ℤ) * tl (t f) i) + b * ((q2 i : ℤ) * tl (t f) i)) + a * (b' * ((q1 i : ℤ) * tl (t f) i) + b * ((q3 i : ℤ) * tl (t f) i)) :=
        fun i _ => by push_cast; ring
      rw [sum_congr rfl this]
      simp only [sum_add_distrib, ← mul_sum, l0, l1, l2, l3, b0, cv]; ring
    · simp only [sum_add_distrib, ← mul_sum, s0, s1, s2, s3]
      calc _ = (a + a') * (b + b') * (2 ^ 29 + 2 ^ 26 + 2 ^ 24) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.mul_le_mul hx hy).trans (by norm_num))
  · simp only [pk_mul, pk_add]
    rw [dig_diff hT _ _ hf (two _ _ _ _ (by omega) s1 s3) (two _ _ _ _ (by omega) s0 s2) (twoz _ _ _ _ _ _ l1 l3) (twoz _ _ _ _ _ _ l0 l2)]
    simp only [bx, cv]; ring
  · simp only [pk_mul, pk_add]
    rw [dig_diff hT _ _ hf (two _ _ _ _ (by omega) s2 s3) (two _ _ _ _ (by omega) s0 s1) (twoz _ _ _ _ _ _ l2 l3) (twoz _ _ _ _ _ _ l0 l1)]
    simp only [by', cv]; ring
  · have r1 := two 1 1 q0 q3 (by norm_num) s0 s3; have r2 := two 1 1 q1 q2 (by norm_num) s1 s2
    have r3 := twoz 1 1 _ _ _ _ l0 l3; have r4 := twoz 1 1 _ _ _ _ l1 l2
    simp only [one_mul] at r1 r2 r3 r4
    simp only [pk_add]
    rw [dig_diff hT _ _ hf r1 r2 r3 r4]
    simp only [bd, cv]; push_cast; ring
theorem comb_dig {W0 W1 W2 W3 TV : ℕ} {M : ℕ → ℕ → ℤ} {t : ℕ → ℕ → ℤ}
    (h0 : WOK W0 (M 0)) (h1 : WOK W1 (M 1)) (h2 : WOK W2 (M 2)) (h3 : WOK W3 (M 3)) (hT : TOK TV t)
    {a a' b b' : ℕ} (hx : a + a' ≤ 2965820) (hy : b + b' ≤ 2965820) {f : ℕ} (hf : f < 4) :
    (dig ((a' * (b' * W0 + b * W2) + a * (b' * W1 + b * W3)) * TV) (128 * (35 * f + 34)) : ℤ)
      = (a + a') * (b + b') * K0 + b0 (cv M t f) a a' b b' ∧
    (dig (((b' * W1 + b * W3) + ZW - (b' * W0 + b * W2)) * TV) (128 * (35 * f + 34)) : ℤ) = K1 + bx (cv M t f) b b' ∧
    (dig (((a' * W2 + a * W3) + ZW - (a' * W0 + a * W1)) * TV) (128 * (35 * f + 34)) : ℤ) = K1 + by' (cv M t f) a a' ∧
    (dig ((W0 + W3 + ZW - (W1 + W2)) * TV) (128 * (35 * f + 34)) : ℤ) = K1 + bd (cv M t f) := by
  obtain ⟨q0, e0, w0⟩ := h0
  obtain ⟨q1, e1, w1⟩ := h1
  obtain ⟨q2, e2, w2⟩ := h2
  obtain ⟨q3, e3, w3⟩ := h3
  rw [w0, w1, w2, w3]
  exact comb_dig0 e0 e1 e2 e3 hT hx hy hf
end SigmaFourteen.PartB
