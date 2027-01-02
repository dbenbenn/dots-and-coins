import Definitions.Def_SigmaFourteen
import Solutions.Sigma14.PartA1
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# A lower bound for the budget

`Core` contains the region `|p| < 1`, `|q| < f p` with the concave function
`f p = min ((2 - |p|) / 3) √((53/50 - p²) / 3)`. Its area `4 ∫₀¹ f` is bounded below by the trapezoid sum with 1000 cells, with
the values of `f` rounded down to multiples of `10⁻⁸`; the sum is a kernel computation on natural numbers.
-/

set_option autoImplicit false

noncomputable section

namespace SigmaFourteen.PartC7

open MeasureTheory Set

/-! ### The region under a graph -/

/-- half the length of the section of `Core` at `p` -/
def f (p : ℝ) : ℝ := min ((2 - |p|) / 3) √((53 / 50 - p ^ 2) / 3)

lemma continuous_f : Continuous f := by unfold f; fun_prop

lemma f_neg (p : ℝ) : f (-p) = f p := by simp [f]

lemma f_nonneg {p : ℝ} (hp : |p| ≤ 1) : 0 ≤ f p :=
  le_min (by linarith) (Real.sqrt_nonneg _)

lemma mem_Hex_of {y : PQ} (h1 : |y.1| ≤ 1) (h2 : |y.2| ≤ (2 - |y.1|) / 3) : y ∈ Hex := by
  intro i j
  simp only [ip, latPt, nsq]
  have ha : y.1 * (2 * (i : ℝ) + j) ≤ |y.1| * |2 * (i : ℝ) + j| := by
    rw [← abs_mul]; exact le_abs_self _
  have hb : y.2 * (j : ℝ) ≤ (2 - |y.1|) / 3 * |(j : ℝ)| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  have key : 2 * (|y.1| * |2 * (i : ℝ) + j|) + 2 * (2 - |y.1|) * |(j : ℝ)|
      ≤ |2 * (i : ℝ) + j| ^ 2 + 3 * |(j : ℝ)| ^ 2 := by
    obtain ⟨A, hA⟩ : ∃ A : ℤ, A = |2 * i + j| := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B : ℤ, B = |j| := ⟨_, rfl⟩
    have eA : |2 * (i : ℝ) + j| = (A : ℝ) := by rw [hA]; push_cast; rfl
    have eB : |(j : ℝ)| = (B : ℝ) := by rw [hB]; push_cast; rfl
    have hA0 : 0 ≤ A := hA ▸ abs_nonneg _
    have hB0 : 0 ≤ B := hB ▸ abs_nonneg _
    have hpar : (A - B) % 2 = 0 := by
      rcases abs_cases (2 * i + j) with h | h <;> rcases abs_cases j with h' | h' <;> omega
    have k1 : 2 * A + 2 * B ≤ A ^ 2 + 3 * B ^ 2 := by
      rcases eq_or_lt_of_le hB0 with h | h
      · subst h
        have : A = 0 ∨ 2 ≤ A := by omega
        rcases this with h | h
        · subst h; simp
        · nlinarith
      · nlinarith [sq_nonneg (A - 1)]
    have k2 : 4 * B ≤ A ^ 2 + 3 * B ^ 2 := by
      have : B = 0 ∨ (B = 1 ∧ 1 ≤ A) ∨ 2 ≤ B := by omega
      rcases this with h | ⟨h, h'⟩ | h
      · subst h; positivity
      · subst h; nlinarith
      · nlinarith [sq_nonneg A]
    rw [eA, eB]
    have k1' : 2 * (A : ℝ) + 2 * B ≤ A ^ 2 + 3 * B ^ 2 := by exact_mod_cast k1
    have k2' : 4 * (B : ℝ) ≤ A ^ 2 + 3 * B ^ 2 := by exact_mod_cast k2
    nlinarith [mul_le_mul_of_nonneg_left k1' (abs_nonneg y.1),
      mul_le_mul_of_nonneg_left k2' (sub_nonneg.2 h1)]
  rw [sq_abs, sq_abs] at key
  linarith

lemma region_subset : regionBetween (fun p => -f p) f (Ioc (-1) 1) ⊆ Core := by
  rintro ⟨p, q⟩ ⟨hp, hq⟩
  simp only [mem_Ioc, mem_Ioo] at hp hq
  have hp1 : |p| ≤ 1 := abs_le.2 ⟨hp.1.le, hp.2⟩
  have hq1 : |q| ≤ f p := (abs_lt.2 hq).le
  refine ⟨mem_Hex_of hp1 (hq1.trans (min_le_left _ _)), ?_⟩
  have h0 : 0 ≤ (53 / 50 - p ^ 2) / 3 := by
    have := sq_abs p
    nlinarith [abs_nonneg p]
  have h := pow_le_pow_left₀ (abs_nonneg q) (hq1.trans (min_le_right _ _)) 2
  rw [Real.sq_sqrt h0, sq_abs] at h
  simp only [nsq, cap]
  linarith

lemma volume_Core_ne_top : volume Core ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [PartA1.volume_Hex]; simp) (measure_mono fun _ h => h.1)

lemma four_integral_le : 4 * ∫ p in (0 : ℝ)..1, f p ≤ volume.real Core := by
  have hi : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b =>
    continuous_f.intervalIntegrable a b
  have h1 : volume (regionBetween (fun p => -f p) f (Ioc (-1) 1))
      = ENNReal.ofReal (∫ p in Ioc (-1 : ℝ) 1, (f - fun p => -f p) p) := by
    rw [Measure.volume_eq_prod]
    refine volume_regionBetween_eq_integral ?_ ?_ measurableSet_Ioc fun x hx => ?_
    · exact (continuous_f.neg.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    · exact (continuous_f.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    · have := f_nonneg (abs_le.2 ⟨hx.1.le, hx.2⟩)
      linarith
  have h2 : ∫ p in Ioc (-1 : ℝ) 1, (f - fun p => -f p) p = 4 * ∫ p in (0 : ℝ)..1, f p := by
    rw [← intervalIntegral.integral_of_le (by norm_num)]
    have e : ∀ p, (f - fun p => -f p) p = 2 * f p := fun p => by simp; ring
    simp only [e]
    rw [intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add_adjacent_intervals (hi (-1) 0) (hi 0 1)]
    have : ∫ p in (0 : ℝ)..1, f p = ∫ p in (-1 : ℝ)..0, f p := by
      have := intervalIntegral.integral_comp_neg (a := 0) (b := 1) f
      simpa [f_neg] using this
    rw [this]; ring
  have h3 := measure_mono (μ := volume) region_subset
  rw [h1, h2] at h3
  exact (ENNReal.ofReal_le_iff_le_toReal volume_Core_ne_top).1 h3

/-! ### One trapezoid -/

/-- `u` is a lower value of `f` at `a` -/
def Low (a u : ℝ) : Prop := 0 ≤ u ∧ 3 * u ≤ 2 - a ∧ a ^ 2 + 3 * u ^ 2 ≤ 53 / 50

lemma chord_le {a b u v s t : ℝ} (hu : Low a u) (hv : Low b v) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) : s * u + t * v ≤ f (s * a + t * b) := by
  obtain ⟨u0, u1, u2⟩ := hu
  obtain ⟨v0, v1, v2⟩ := hv
  refine le_min ?_ (Real.le_sqrt_of_sq_le ?_)
  · rw [abs_of_nonneg (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left u1 hs, mul_le_mul_of_nonneg_left v1 ht]
  · have e : s = 1 - t := by linarith
    subst e
    nlinarith [mul_le_mul_of_nonneg_left u2 hs, mul_le_mul_of_nonneg_left v2 ht,
      mul_nonneg (mul_nonneg hs ht) (sq_nonneg (a - b)),
      mul_nonneg (mul_nonneg hs ht) (sq_nonneg (u - v))]

lemma trapezoid_le {a b u v : ℝ} (hu : Low a u) (hv : Low b v) (ha : 0 ≤ a) (hab : a < b) :
    (b - a) * (u + v) / 2 ≤ ∫ p in a..b, f p := by
  have h0 : 0 < b - a := sub_pos.2 hab
  have e : ∫ p in a..b, (u + (v - u) / (b - a) * (p - a)) = (b - a) * (u + v) / 2 := by
    rw [intervalIntegral.integral_add (by simp)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (by simp) (by simp)]
    simp only [intervalIntegral.integral_const, integral_id, smul_eq_mul]
    field_simp
    ring
  rw [← e]
  refine intervalIntegral.integral_mono_on hab.le (Continuous.intervalIntegrable (by fun_prop) _ _)
    (continuous_f.intervalIntegrable _ _) fun x hx => ?_
  have := chord_le (s := (b - x) / (b - a)) (t := (x - a) / (b - a)) hu hv ha (ha.trans hab.le)
    (div_nonneg (sub_nonneg.2 hx.2) h0.le) (div_nonneg (sub_nonneg.2 hx.1) h0.le)
    (by field_simp; ring)
  convert this using 1
  · field_simp; ring
  · congr 1; field_simp; ring

/-! ### The sum, on natural numbers -/

/-- Newton steps for the square root -/
def newton (x : ℕ) : ℕ → ℕ → ℕ
  | 0, s => s
  | k + 1, s => newton x k ((s + x / s) / 2)

/-- candidate for `10⁸ f (i / 1000)`, rounded down -/
def cand (i : ℕ) : ℕ :=
  min (10 ^ 8 * (2000 - i) / 3000)
    (newton (10 ^ 16 * (53000000 - 50 * i ^ 2) / 150000000) 9 (10 ^ 8) - 1)

/-- the candidate if it is correct, else `0` -/
def G (i : ℕ) : ℕ :=
  if 3000 * cand i + 10 ^ 8 * i ≤ 2000 * 10 ^ 8 ∧
    50 * 10 ^ 16 * i ^ 2 + 150000000 * cand i ^ 2 ≤ 53000000 * 10 ^ 16 then cand i else 0

/-- twice the trapezoid sum -/
def acc : ℕ → ℕ
  | 0 => 0
  | n + 1 => acc n + (G n + G (n + 1))

lemma acc_ge : (13 * 10 ^ 7 + 91 * 24568) * 10 ^ 11 ≤ 14 * 10 ^ 7 * acc 1000 := by
  decide +kernel

lemma G_low {i : ℕ} (hi : i ≤ 1000) : Low ((i : ℝ) / 1000) ((G i : ℝ) / 10 ^ 8) := by
  have hi' : (i : ℝ) ≤ 1000 := by exact_mod_cast hi
  have hi0 : (0 : ℝ) ≤ i := by positivity
  unfold G
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h
    have h1' : 3000 * (cand i : ℝ) + 10 ^ 8 * i ≤ 2000 * 10 ^ 8 := by exact_mod_cast h1
    have h2' : 50 * 10 ^ 16 * (i : ℝ) ^ 2 + 150000000 * (cand i : ℝ) ^ 2 ≤ 53000000 * 10 ^ 16 := by
      exact_mod_cast h2
    exact ⟨by positivity, by linarith, by ring_nf at h2' ⊢; linarith⟩
  · refine ⟨by simp, by simp; linarith, ?_⟩
    simp only [Nat.cast_zero, zero_div]
    nlinarith

lemma acc_le {n : ℕ} (hn : n ≤ 1000) :
    (acc n : ℝ) / (2 * 10 ^ 11) ≤ ∫ p in (0 : ℝ)..((n : ℝ) / 1000), f p := by
  induction n with
  | zero => simp [acc]
  | succ n ih =>
    have h1 := ih (by omega)
    have h2 := trapezoid_le (G_low (i := n) (by omega)) (G_low hn) (by positivity)
      (by push_cast; linarith)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (continuous_f.intervalIntegrable 0 ((n : ℝ) / 1000)) (continuous_f.intervalIntegrable _ _)]
    refine le_trans (le_of_eq ?_) (add_le_add h1 h2)
    simp only [acc]
    push_cast
    ring

theorem budget_ge : (24568 : ℝ) / 10 ^ 7 ≤ budget := by
  have h1 := acc_le (n := 1000) le_rfl
  have h2 := four_integral_le
  have h3 : ((13 * 10 ^ 7 + 91 * 24568) * 10 ^ 11 : ℝ) ≤ 14 * 10 ^ 7 * (acc 1000 : ℝ) := by
    exact_mod_cast acc_ge
  rw [show ((1000 : ℕ) : ℝ) / 1000 = 1 by norm_num] at h1
  unfold budget
  linarith

end SigmaFourteen.PartC7
