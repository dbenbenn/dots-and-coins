import Solutions.Sigma15.NumP
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic
/-!
# Packed strings: values, uniqueness of the lanes, lane operations
-/
set_option autoImplicit false
namespace SigmaFifteen.Num
open Finset

@[simp] theorem add' (a b : ℕ) : Nat.add a b = a + b := rfl
@[simp] theorem sub' (a b : ℕ) : Nat.sub a b = a - b := rfl
@[simp] theorem mul' (a b : ℕ) : Nat.mul a b = a * b := rfl
@[simp] theorem div' (a b : ℕ) : Nat.div a b = a / b := rfl
@[simp] theorem mod' (a b : ℕ) : Nat.mod a b = a % b := rfl
@[simp] theorem shl' (a b : ℕ) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
@[simp] theorem shr' (a b : ℕ) : Nat.shiftRight a b = a / 2 ^ b := Nat.shiftRight_eq_div_pow a b
@[simp] theorem land' (a b : ℕ) : Nat.land a b = a &&& b := rfl
@[simp] theorem pow' (a b : ℕ) : Nat.pow a b = a ^ b := rfl

/-- the number with the lanes `f 0, …, f (n - 1)` of `w` bits -/
def val (w n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ i ∈ range n, f i * 2 ^ (w * i)

theorem val_succ (w n : ℕ) (f : ℕ → ℕ) : val w (n + 1) f = f 0 + 2 ^ w * val w n (fun i => f (i + 1)) := by
  unfold val
  rw [sum_range_succ', mul_sum, add_comm]
  simp only [mul_zero, pow_zero, mul_one]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.mul_succ, pow_add]; ring

theorem val_congr {w n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) : val w n f = val w n g :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.1 hi)]

theorem val_lt {w n : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < 2 ^ w) : val w n f < 2 ^ (w * n) := by
  induction n generalizing f with
  | zero => simp [val]
  | succ n ih =>
    rw [val_succ, Nat.mul_succ, pow_add, mul_comm (2 ^ (w * n))]
    have h1 := ih (f := fun i => f (i + 1)) fun i hi => h (i + 1) (by omega)
    have h0 := h 0 (by omega)
    calc _ < 2 ^ w + 2 ^ w * val w n (fun i => f (i + 1)) := by omega
      _ = 2 ^ w * (val w n (fun i => f (i + 1)) + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h1

/-- the lanes are determined by the number -/
theorem val_lane {w n : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < 2 ^ w) {k : ℕ} (hk : k < n) : val w n f / 2 ^ (w * k) % 2 ^ w = f k := by
  induction n generalizing f k with
  | zero => omega
  | succ n ih =>
    rw [val_succ]
    have h0 := h 0 (by omega)
    cases k with
    | zero => simp [Nat.mod_eq_of_lt h0]
    | succ k =>
      rw [Nat.mul_succ, add_comm (w * k), pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h0, zero_add]
      exact ih (f := fun i => f (i + 1)) (fun i hi => h (i + 1) (by omega)) (by omega)

theorem val_inj {w n : ℕ} {f g : ℕ → ℕ} (hf : ∀ i < n, f i < 2 ^ w) (hg : ∀ i < n, g i < 2 ^ w) (h : val w n f = val w n g) : ∀ i < n, f i = g i :=
  fun i hi => by rw [← val_lane hf hi, ← val_lane hg hi, h]

theorem val_add (w n : ℕ) (f g : ℕ → ℕ) : val w n f + val w n g = val w n fun i => f i + g i := by
  simp only [val, add_mul, sum_add_distrib]
theorem val_mul (w n c : ℕ) (f : ℕ → ℕ) : c * val w n f = val w n fun i => c * f i := by
  simp only [val, mul_sum, mul_assoc]
theorem val_mono {w n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i ≤ g i) : val w n f ≤ val w n g :=
  sum_le_sum fun i hi => Nat.mul_le_mul_right _ (h i (mem_range.1 hi))
theorem val_sub {w n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, g i ≤ f i) : val w n f - val w n g = val w n fun i => f i - g i := by
  have : val w n (fun i => f i - g i) + val w n g = val w n f := by
    rw [val_add]; exact val_congr fun i hi => Nat.sub_add_cancel (h i hi)
  omega
theorem val_div {w n c : ℕ} (hc : 0 < c) {f : ℕ → ℕ} (h : ∀ i < n, c ∣ f i) : val w n f / c = val w n fun i => f i / c := by
  apply Nat.div_eq_of_eq_mul_right hc
  rw [val_mul]; exact val_congr fun i hi => (Nat.mul_div_cancel' (h i hi)).symm

/-- lanewise `and` -/
theorem val_and {w n : ℕ} {f g : ℕ → ℕ} (hf : ∀ i < n, f i < 2 ^ w) (hg : ∀ i < n, g i < 2 ^ w) :
    val w n f &&& val w n g = val w n fun i => f i &&& g i := by
  induction n generalizing f g with
  | zero => simp [val]
  | succ n ih =>
    rw [val_succ, val_succ, val_succ]
    apply Nat.eq_of_testBit_eq
    intro j
    have hf0 := hf 0 (by omega); have hg0 := hg 0 (by omega)
    have ha0 : f 0 &&& g 0 < 2 ^ w := lt_of_le_of_lt Nat.and_le_left hf0
    rw [← ih (f := fun i => f (i + 1)) (g := fun i => g (i + 1)) (fun i hi => hf _ (by omega)) (fun i hi => hg _ (by omega))]
    rw [Nat.testBit_and, add_comm (f 0), add_comm (g 0), add_comm (f 0 &&& g 0), Nat.testBit_two_pow_mul_add _ hf0, Nat.testBit_two_pow_mul_add _ hg0,
      Nat.testBit_two_pow_mul_add _ ha0]
    split_ifs <;> simp [Nat.testBit_and]

/-- **`monus` is the lanewise difference cut at `0`**: lanes of `w + 1` bits, values below `2 ^ w`. -/
theorem monus_val {w n : ℕ} {f g : ℕ → ℕ} (hf : ∀ i < n, f i < 2 ^ w) (hg : ∀ i < n, g i < 2 ^ w) :
    monus w (val (w + 1) n fun _ => 2 ^ w) (val (w + 1) n f) (val (w + 1) n g) = val (w + 1) n fun i => f i - g i := by
  have h2 : 2 ^ (w + 1) = 2 * 2 ^ w := by ring
  have hp : 0 < 2 ^ w := by positivity
  simp only [monus, add', sub', land', shr']
  rw [val_add, val_sub (fun i hi => by have := hg i hi; omega)]
  have ht : ∀ i < n, f i + 2 ^ w - g i < 2 ^ (w + 1) := fun i hi => by have := hf i hi; omega
  rw [val_and ht (fun i _ => by omega)]
  have hb : ∀ i < n, (f i + 2 ^ w - g i) &&& 2 ^ w = if g i ≤ f i then 2 ^ w else 0 := by
    intro i hi
    rw [Nat.and_two_pow]
    have h1 := hf i hi; have h3 := hg i hi
    split_ifs with h
    · have : (f i + 2 ^ w - g i).testBit w = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have : (f i + 2 ^ w - g i) / 2 ^ w = 1 := by
          rw [Nat.div_eq_iff hp]; omega
        simp [this]
      simp [this]
    · have : (f i + 2 ^ w - g i).testBit w = false := Nat.testBit_lt_two_pow (by omega)
      simp [this]
  rw [val_congr hb, val_div hp (fun i _ => by split_ifs <;> simp), val_sub (fun i _ => Nat.div_le_self _ _)]
  have hc : ∀ i < n, (if g i ≤ f i then 2 ^ w else 0) - (if g i ≤ f i then 2 ^ w else 0) / 2 ^ w = if g i ≤ f i then 2 ^ w - 1 else 0 := by
    intro i _; split_ifs <;> simp [Nat.div_self hp]
  rw [val_congr hc, val_and ht (fun i _ => by split_ifs <;> omega)]
  refine val_congr fun i hi => ?_
  have h1 := hf i hi; have h3 := hg i hi
  split_ifs with h
  · rw [Nat.and_two_pow_sub_one_eq_mod, show f i + 2 ^ w - g i = f i - g i + 2 ^ w by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.and_zero]; omega

/-! ### Formats -/
/-- a format as made by `mkFmt`, for a divisor `n` of the turn -/
structure Fmt.OK (F : Fmt) : Prop where
  n64 : 64 ≤ F.n
  n1536 : F.n ≤ 1536
  dvd : F.T * F.n = TU
  w : 128 ≤ F.w
  BN : F.BN = 2 ^ (F.w * F.n) - 1
  J : F.J = val F.w F.n fun _ => 1

theorem val_one_mul (w n : ℕ) : val w n (fun _ => 1) * (2 ^ w - 1) + 1 = 2 ^ (w * n) := by
  induction n with
  | zero => simp [val]
  | succ n ih =>
    rw [val_succ, Nat.mul_succ, pow_add, ← ih]
    have : 0 < 2 ^ w := by positivity
    obtain ⟨c, hc⟩ : ∃ c, 2 ^ w = c + 1 := ⟨2 ^ w - 1, by omega⟩
    rw [hc]; simp only [Nat.add_sub_cancel]; ring

theorem mkFmt_ok {n w : ℕ} (h1 : 64 ≤ n) (h2 : n ≤ 1536) (hd : n ∣ TU) (hw : 128 ≤ w) : (mkFmt n w).OK := by
  refine ⟨h1, h2, Nat.div_mul_cancel hd, hw, by simp [mkFmt, Nat.shiftLeft_eq], ?_⟩
  simp only [mkFmt, sub', div', shl', one_mul, mul']
  have := val_one_mul w n
  apply Nat.div_eq_of_eq_mul_left
  · have : 2 ^ 128 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
    omega
  · omega

variable {F : Fmt} {f g : ℕ → ℕ}
theorem fmonus_val (hF : F.OK) (hf : ∀ i < F.n, f i < 2 ^ (F.w - 1)) (hg : ∀ i < F.n, g i < 2 ^ (F.w - 1)) :
    fmonus F (val F.w F.n f) (val F.w F.n g) = val F.w F.n fun i => f i - g i := by
  have hw : F.w = F.w - 1 + 1 := by have := hF.w; omega
  have := monus_val hf hg
  rw [← hw] at this
  rw [← this]; simp only [fmonus, sub', shl', hF.J, mul_comm _ (2 ^ (F.w - 1)), val_mul, mul_one]
theorem fmax_val (hF : F.OK) (hf : ∀ i < F.n, f i < 2 ^ (F.w - 1)) (hg : ∀ i < F.n, g i < 2 ^ (F.w - 1)) :
    fmax F (val F.w F.n f) (val F.w F.n g) = val F.w F.n fun i => max (f i) (g i) := by
  rw [fmax, fmonus_val hF hf hg, add', val_add]; exact val_congr fun i _ => by omega
theorem fmin_val (hF : F.OK) (hf : ∀ i < F.n, f i < 2 ^ (F.w - 1)) (hg : ∀ i < F.n, g i < 2 ^ (F.w - 1)) :
    fmin F (val F.w F.n f) (val F.w F.n g) = val F.w F.n fun i => min (f i) (g i) := by
  rw [fmin, fmonus_val hF hf hg, sub', val_sub fun i _ => by omega]; exact val_congr fun i _ => by omega

/-! ### Residues modulo `B ^ n - 1` -/
theorem two_pow_modEq (hF : F.OK) (k : ℕ) : 2 ^ (F.w * k) ≡ 2 ^ (F.w * (k % F.n)) [MOD F.BN] := by
  have h1 : 2 ^ (F.w * F.n) ≡ 1 [MOD F.BN] := by
    rw [hF.BN]; exact (Nat.modEq_iff_dvd' Nat.one_le_two_pow).2 dvd_rfl |>.symm
  conv_lhs => rw [← Nat.div_add_mod k F.n, Nat.mul_add, pow_add, ← mul_assoc, pow_mul]
  simpa using (h1.pow (k / F.n)).mul_right (2 ^ (F.w * (k % F.n)))

/-- a residue whose lanes are known and not all full -/
theorem mod_eq_val (hF : F.OK) {a : ℕ} (h : a ≡ val F.w F.n f [MOD F.BN]) (hf : ∀ i < F.n, f i < 2 ^ F.w - 1) : a % F.BN = val F.w F.n f := by
  rw [h, Nat.mod_eq_of_lt]
  have h1 := val_mono (w := F.w) (f := f) (g := fun _ => 2 ^ F.w - 2) (n := F.n) fun i hi => by have := hf i hi; omega
  have h2 := val_one_mul F.w F.n
  have h3 : val F.w F.n (fun _ => 2 ^ F.w - 2) + val F.w F.n (fun _ => 1) = val F.w F.n (fun _ => 1) * (2 ^ F.w - 1) := by
    rw [val_add, mul_comm, val_mul]; refine val_congr fun i _ => ?_
    have : 2 ^ 1 ≤ 2 ^ F.w := Nat.pow_le_pow_right (by norm_num) (by have := hF.w; omega)
    omega
  have h4 : 0 < val F.w F.n fun _ => 1 := by
    have := hF.n64
    exact lt_of_lt_of_le (by norm_num : 0 < 1 * 2 ^ (F.w * 0)) (single_le_sum (f := fun i => 1 * 2 ^ (F.w * i)) (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega)))
  rw [hF.BN]; omega

end SigmaFifteen.Num
