import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
/-! The three-point method: a layered second-order lower bound of a maximum, and positive kernels. -/
namespace SigmaFourteen
open Finset

/-- `N ≥ 1` events: `t (t + 1) ≥ 2 t N - N (N - 1)`, and the right side is at most `0` for `N = 0`. -/
theorem count_ineq (t N : ℕ) :
    2 * (t : ℝ) * N - N * (N - 1) ≤ if N = 0 then (0 : ℝ) else (t : ℝ) * (t + 1) := by
  split_ifs with h
  · subst h; simp
  · have key : (0 : ℝ) ≤ ((t : ℝ) - N) * (t - N + 1) := by
      rcases le_or_gt N t with h1 | h1
      · have : (N : ℝ) ≤ t := by exact_mod_cast h1
        exact mul_nonneg (by linarith) (by linarith)
      · have : (t : ℝ) + 1 ≤ N := by exact_mod_cast h1
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    nlinarith [key]

/-- Pointwise form with indicators. -/
theorem ind_ineq {ι : Type*} [DecidableEq ι] (s : Finset ι) (P : ι → Prop) [DecidablePred P] (t : ℕ) :
    2 * (t : ℝ) * ∑ j ∈ s, (if P j then (1 : ℝ) else 0) -
      ∑ j ∈ s, ∑ l ∈ s.erase j, (if P j then (1 : ℝ) else 0) * (if P l then 1 else 0) ≤
      if ∃ j ∈ s, P j then (t : ℝ) * (t + 1) else 0 := by
  have h1 : ∑ j ∈ s, (if P j then (1 : ℝ) else 0) = ((s.filter P).card : ℝ) := by simp
  have h2 : ∑ j ∈ s, ∑ l ∈ s.erase j, (if P j then (1 : ℝ) else 0) * (if P l then 1 else 0) =
      ((s.filter P).card : ℝ) * ((s.filter P).card - 1) := by
    have : ∀ j ∈ s, ∑ l ∈ s.erase j, (if P j then (1 : ℝ) else 0) * (if P l then 1 else 0) =
        (if P j then (1 : ℝ) else 0) * ((s.filter P).card - 1) := by
      intro j hj
      rw [← mul_sum]
      by_cases hP : P j
      · rw [← h1, ← add_sum_erase s _ hj]; simp [hP]
      · simp [hP]
    rw [sum_congr rfl this, ← sum_mul, h1]
  rw [h1, h2]
  refine (count_ineq t _).trans (le_of_eq ?_)
  by_cases h : ∃ j ∈ s, P j
  · have : (s.filter P).card ≠ 0 := by
      obtain ⟨j, hj, hP⟩ := h
      exact card_ne_zero_of_mem (mem_filter.2 ⟨hj, hP⟩)
    simp [h, this]
  · have : (s.filter P).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]; intro j hj hP; exact h ⟨j, hj, hP⟩
    rw [if_pos (by exact_mod_cast this), if_neg h]

/-- The positive kernel `cos (m (θ_j - θ_l))` with coefficients. -/
theorem cos_kernel_nonneg {ι : Type*} (s : Finset ι) (c θ : ι → ℝ) (m : ℝ) :
    0 ≤ ∑ j ∈ s, ∑ l ∈ s, c j * c l * Real.cos (m * (θ j - θ l)) := by
  have : ∑ j ∈ s, ∑ l ∈ s, c j * c l * Real.cos (m * (θ j - θ l)) =
      (∑ j ∈ s, c j * Real.cos (m * θ j)) ^ 2 + (∑ j ∈ s, c j * Real.sin (m * θ j)) ^ 2 := by
    rw [sq, sq, sum_mul_sum, sum_mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    rw [mul_sub, Real.cos_sub]; ring
  rw [this]; positivity

open MeasureTheory in
theorem integral_ind {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : ∫ x in (0 : ℝ)..1, (if x < u then (1 : ℝ) else 0) = u := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    show (fun x : ℝ => if x < u then (1 : ℝ) else 0) = (Set.Iio u).indicator (fun _ => 1) from by
      ext x; simp [Set.indicator, Set.mem_Iio],
    setIntegral_indicator measurableSet_Iio]
  have : Set.Icc (0 : ℝ) 1 ∩ Set.Iio u = Set.Ico 0 u := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iio, Set.mem_Ico]
    constructor
    · rintro ⟨⟨a, _⟩, c⟩; exact ⟨a, c⟩
    · rintro ⟨a, c⟩; exact ⟨⟨a, by linarith⟩, c⟩
  rw [this]; simp [h0]

theorem intble_ind (u : ℝ) : IntervalIntegrable (fun x : ℝ => if x < u then (1 : ℝ) else 0) MeasureTheory.volume 0 1 := by
  have : Antitone (fun x : ℝ => if x < u then (1 : ℝ) else 0) := by
    intro a b h; dsimp only; split_ifs with h1 h2 h2 <;> first | (exfalso; exact h1 (lt_of_le_of_lt h h2)) | (exfalso; exact h2 (lt_of_le_of_lt h h1)) | norm_num
  exact this.intervalIntegrable

/-- One layer: `M` bounds all `u j ∈ [0, 1]`. -/
theorem layer {ι : Type*} [DecidableEq ι] (s : Finset ι) (u : ι → ℝ) (h0 : ∀ j ∈ s, 0 ≤ u j) (h1 : ∀ j ∈ s, u j ≤ 1)
    (M : ℝ) (hM0 : 0 ≤ M) (hM1 : M ≤ 1) (hM : ∀ j ∈ s, u j ≤ M) (t : ℕ) :
    2 * (t : ℝ) * ∑ j ∈ s, u j - ∑ j ∈ s, ∑ l ∈ s.erase j, min (u j) (u l) ≤ t * (t + 1) * M := by
  have e1 : ∑ j ∈ s, u j = ∫ x in (0 : ℝ)..1, ∑ j ∈ s, (if x < u j then (1 : ℝ) else 0) := by
    rw [intervalIntegral.integral_finsetSum fun j _ => intble_ind _]
    exact sum_congr rfl fun j hj => (integral_ind (h0 j hj) (h1 j hj)).symm
  have pr : ∀ a b x : ℝ, (if x < a then (1 : ℝ) else 0) * (if x < b then 1 else 0) = if x < min a b then 1 else 0 := by
    intro a b x; by_cases ha : x < a <;> by_cases hb : x < b <;> simp [ha, hb]
  have i2 : ∀ j ∈ s, IntervalIntegrable (fun x : ℝ => ∑ l ∈ s.erase j, (if x < min (u j) (u l) then (1 : ℝ) else 0))
      MeasureTheory.volume 0 1 := fun j _ => by
    have := IntervalIntegrable.sum (s.erase j) (f := fun l => fun x : ℝ => if x < min (u j) (u l) then (1 : ℝ) else 0)
      (μ := MeasureTheory.volume) (a := 0) (b := 1) fun l _ => intble_ind _
    simpa [Finset.sum_fn] using this
  have e2 : ∑ j ∈ s, ∑ l ∈ s.erase j, min (u j) (u l) =
      ∫ x in (0 : ℝ)..1, ∑ j ∈ s, ∑ l ∈ s.erase j, (if x < min (u j) (u l) then (1 : ℝ) else 0) := by
    rw [intervalIntegral.integral_finsetSum i2]
    refine sum_congr rfl fun j hj => ?_
    rw [intervalIntegral.integral_finsetSum fun l _ => intble_ind _]
    exact sum_congr rfl fun l hl => (integral_ind (le_min (h0 j hj) (h0 l (mem_of_mem_erase hl)))
      ((min_le_left _ _).trans (h1 j hj))).symm
  have i1 : IntervalIntegrable (fun x : ℝ => ∑ j ∈ s, (if x < u j then (1 : ℝ) else 0)) MeasureTheory.volume 0 1 := by
    have := IntervalIntegrable.sum s (f := fun j => fun x : ℝ => if x < u j then (1 : ℝ) else 0)
      (μ := MeasureTheory.volume) (a := 0) (b := 1) fun l _ => intble_ind _
    simpa [Finset.sum_fn] using this
  have i3 : IntervalIntegrable (fun x : ℝ => ∑ j ∈ s, ∑ l ∈ s.erase j, (if x < min (u j) (u l) then (1 : ℝ) else 0))
      MeasureTheory.volume 0 1 := by
    have := IntervalIntegrable.sum s (f := fun j => fun x : ℝ => ∑ l ∈ s.erase j, if x < min (u j) (u l) then (1 : ℝ) else 0)
      (μ := MeasureTheory.volume) (a := 0) (b := 1) i2
    simpa [Finset.sum_fn] using this
  rw [e1, e2, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (i1.const_mul _) i3,
    ← integral_ind hM0 hM1, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one ((i1.const_mul _).sub i3) ((intble_ind M).const_mul _) fun x _ => ?_
  have := ind_ineq s (fun j => x < u j) t
  simp only [pr] at this
  refine this.trans ?_
  by_cases h : ∃ j ∈ s, x < u j
  · obtain ⟨j, hj, hx⟩ := h
    rw [if_pos ⟨j, hj, hx⟩, if_pos (hx.trans_le (hM j hj))]; simp
  · rw [if_neg h]; split_ifs <;> positivity
end SigmaFourteen
