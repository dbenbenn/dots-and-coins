import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
/-! From a function of the triangles to a sum over centres. -/
namespace SigmaFourteen
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The ordered triples of distinct indices. -/
def Trip (ι : Type*) [Fintype ι] [DecidableEq ι] : Finset (ι × ι × ι) :=
  univ.filter fun t => t.2.1 ≠ t.1 ∧ t.2.2 ≠ t.1 ∧ t.2.2 ≠ t.2.1

theorem sum_trip (f : ι → ι → ι → ℝ) :
    ∑ t ∈ Trip ι, f t.1 t.2.1 t.2.2 = ∑ k, ∑ j ∈ univ.erase k, ∑ l ∈ (univ.erase k).erase j, f k j l := by
  rw [Trip, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type, ← filter_ne' univ k, sum_filter]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j = k
  · simp [hj]
  · rw [if_pos hj, ← filter_ne' _ j, filter_filter, sum_filter]
    refine sum_congr rfl fun l _ => ?_
    simp [hj]

theorem sum_trip_rot (f : ι → ι → ι → ℝ) :
    ∑ t ∈ Trip ι, f t.1 t.2.1 t.2.2 = ∑ t ∈ Trip ι, f t.2.1 t.2.2 t.1 := by
  refine sum_nbij' (fun t => (t.2.2, t.1, t.2.1)) (fun t => (t.2.1, t.2.2, t.1)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a, b, c⟩ h
    simp only [Trip, mem_filter, mem_univ, true_and] at h ⊢
    exact ⟨h.2.1.symm, h.2.2.symm, h.1⟩
  · rintro ⟨a, b, c⟩ h
    simp only [Trip, mem_filter, mem_univ, true_and] at h ⊢
    exact ⟨h.2.2, h.1.symm, h.2.1.symm⟩
  · rintro ⟨a, b, c⟩ _; rfl
  · rintro ⟨a, b, c⟩ _; rfl
  · rintro ⟨a, b, c⟩ _; rfl

/-- A pair `(k, j)` lies in `n - 2` triples. -/
theorem sum_pair_left (g : ι → ι → ℝ) (n : ℕ) (hn : Fintype.card ι = n) (h3 : 3 ≤ n) (k : ι) :
    ∑ j ∈ univ.erase k, ∑ _l ∈ (univ.erase k).erase j, g k j = ((n : ℝ) - 2) * ∑ j ∈ univ.erase k, g k j := by
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_const, nsmul_eq_mul, card_erase_of_mem hj, card_erase_of_mem (mem_univ _), card_univ, hn, Nat.sub_sub,
    Nat.cast_sub (by omega)]
  norm_num

theorem sum_pair_right (g : ι → ι → ℝ) (n : ℕ) (hn : Fintype.card ι = n) (h3 : 3 ≤ n) (k : ι) :
    ∑ j ∈ univ.erase k, ∑ l ∈ (univ.erase k).erase j, g k l = ((n : ℝ) - 2) * ∑ j ∈ univ.erase k, g k j := by
  rw [← sum_pair_left g n hn h3 k]
  refine sum_comm' fun x y => ?_
  simp only [mem_erase, mem_univ, and_true, ne_eq]
  tauto

/-- **Triangles.**  `C / ((n-1)(n-2))` and the pair terms are spread over the triples; if the symmetrized function of every
triangle is negative, the sum over the centres is negative. -/
theorem centres_neg (n : ℕ) (hn : Fintype.card ι = n) (h3 : 3 ≤ n) (C : ℝ) (S : ι → ι → ℝ) (T : ι → ι → ι → ℝ)
    (hS : ∀ j k, S j k = S k j)
    (h : ∀ a b c : ι, b ≠ a → c ≠ a → c ≠ b →
      3 * C / (((n : ℝ) - 1) * (n - 2)) + (S a b + S b c + S c a) / (n - 2) + (T a b c + T b c a + T c a b) < 0) :
    ∑ k, (C + ∑ j ∈ univ.erase k, S k j + ∑ j ∈ univ.erase k, ∑ l ∈ (univ.erase k).erase j, T k j l) < 0 := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast h3
  have p1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have p2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  set f : ι → ι → ι → ℝ := fun k j l =>
    C / (((n : ℝ) - 1) * (n - 2)) + (S k j + S k l) / (2 * (n - 2)) + T k j l with hf
  have e1 : ∑ k, (C + ∑ j ∈ univ.erase k, S k j + ∑ j ∈ univ.erase k, ∑ l ∈ (univ.erase k).erase j, T k j l) =
      ∑ t ∈ Trip ι, f t.1 t.2.1 t.2.2 := by
    rw [sum_trip]
    refine sum_congr rfl fun k _ => ?_
    have s1 := sum_pair_left (fun _ _ : ι => (1 : ℝ)) n hn h3 k
    have s0 : ∑ j ∈ univ.erase k, (1 : ℝ) = n - 1 := by
      rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, hn, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega)]
      norm_num
    have s2 := sum_pair_left S n hn h3 k
    have s3 := sum_pair_right S n hn h3 k
    simp only [hf, sum_add_distrib, add_div]
    have c1 : ∑ j ∈ univ.erase k, ∑ _l ∈ (univ.erase k).erase j, C / (((n : ℝ) - 1) * (n - 2)) = C := by
      have : ∀ j ∈ univ.erase k, ∑ _l ∈ (univ.erase k).erase j, C / (((n : ℝ) - 1) * (n - 2)) =
          C / (((n : ℝ) - 1) * (n - 2)) * ∑ _l ∈ (univ.erase k).erase j, (1 : ℝ) := by
        intro j _; rw [mul_sum]; simp
      rw [sum_congr rfl this, ← mul_sum, s1, s0]
      field_simp
    have c2 : ∑ j ∈ univ.erase k, ∑ _l ∈ (univ.erase k).erase j, S k j / (2 * ((n : ℝ) - 2)) =
        (∑ j ∈ univ.erase k, S k j) / 2 := by
      simp only [← sum_div]; rw [s2]; field_simp
    have c3 : ∑ j ∈ univ.erase k, ∑ l ∈ (univ.erase k).erase j, S k l / (2 * ((n : ℝ) - 2)) =
        (∑ j ∈ univ.erase k, S k j) / 2 := by
      simp only [← sum_div]; rw [s3]; field_simp
    rw [c1, c2, c3]; ring
  have r1 := sum_trip_rot f
  have r2 := sum_trip_rot fun k j l => f j l k
  have e2 : 3 * ∑ t ∈ Trip ι, f t.1 t.2.1 t.2.2 =
      ∑ t ∈ Trip ι, (f t.1 t.2.1 t.2.2 + f t.2.1 t.2.2 t.1 + f t.2.2 t.1 t.2.1) := by
    have gen : ∀ u v w : ι × ι × ι → ℝ, ∑ t ∈ Trip ι, (u t + v t + w t) =
        ∑ t ∈ Trip ι, u t + ∑ t ∈ Trip ι, v t + ∑ t ∈ Trip ι, w t := fun u v w => by
      rw [sum_add_distrib, sum_add_distrib]
    rw [gen (fun t => f t.1 t.2.1 t.2.2) (fun t => f t.2.1 t.2.2 t.1) (fun t => f t.2.2 t.1 t.2.1), ← r2, ← r1]; ring
  have ne : (Trip ι).Nonempty := by
    obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.1 (show 2 < Fintype.card ι by omega)
    exact ⟨(a, b, c), by simp [Trip, hab.symm, hac.symm, hbc.symm]⟩
  have neg : ∑ t ∈ Trip ι, (f t.1 t.2.1 t.2.2 + f t.2.1 t.2.2 t.1 + f t.2.2 t.1 t.2.1) < 0 := by
    refine sum_neg (fun t ht => ?_) ne
    obtain ⟨a, b, c⟩ := t
    simp only [Trip, mem_filter, mem_univ, true_and] at ht
    refine lt_of_le_of_lt (le_of_eq ?_) (h a b c ht.1 ht.2.1 ht.2.2)
    simp only [hf]
    rw [hS a c, hS b a, hS c b]
    field_simp; ring
  rw [e1]; linarith
end SigmaFourteen
