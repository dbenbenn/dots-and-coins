import Solutions.Sigma14.PartB3
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
/-! Part B4: packed convolutions (digits of a product of packed words). -/
namespace SigmaFourteen.PartB
open Finset

theorem sum_lt_pow {X : ℕ} (hX : 0 < X) (f : ℕ → ℕ) : ∀ K, (∀ n < K, f n < X) → ∑ n ∈ range K, f n * X ^ n < X ^ K
  | 0, _ => by simp
  | K + 1, h => by
    have h1 := sum_lt_pow hX f K fun n hn => h n (by omega)
    have h2 := h K (by omega)
    rw [sum_range_succ, pow_succ]
    have h3 : (f K + 1) * X ^ K ≤ X * X ^ K := Nat.mul_le_mul_right _ h2
    nlinarith

theorem digit_sum {X : ℕ} (hX : 0 < X) (f : ℕ → ℕ) (K s : ℕ) (hs : s < K) (h : ∀ n ≤ s, f n < X) :
    (∑ n ∈ range K, f n * X ^ n) / X ^ s % X = f s := by
  obtain ⟨d, rfl⟩ : ∃ d, K = s + 1 + d := ⟨K - (s + 1), by omega⟩
  rw [sum_range_add, sum_range_succ]
  have h1 := sum_lt_pow hX f s fun n hn => h n (by omega)
  have h2 : ∑ x ∈ range d, f (s + 1 + x) * X ^ (s + 1 + x) = X ^ s * (X * ∑ x ∈ range d, f (s + 1 + x) * X ^ x) := by
    rw [mul_sum, mul_sum]; exact sum_congr rfl fun x _ => by ring
  rw [h2, show (∑ x ∈ range s, f x * X ^ x) + f s * X ^ s + X ^ s * (X * ∑ x ∈ range d, f (s + 1 + x) * X ^ x)
    = (∑ x ∈ range s, f x * X ^ x) + X ^ s * (f s + X * ∑ x ∈ range d, f (s + 1 + x) * X ^ x) by ring,
    Nat.add_mul_div_left _ _ (pow_pos hX s), Nat.div_eq_of_lt h1, zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h s le_rfl)]

/-- every number is the sum of its digits -/
theorem sum_digits {X : ℕ} (hX : 0 < X) (N : ℕ) : ∀ K, N < X ^ K → N = ∑ n ∈ range K, N / X ^ n % X * X ^ n := by
  have key : ∀ K, N % X ^ K = ∑ n ∈ range K, N / X ^ n % X * X ^ n := by
    intro K
    induction K with
    | zero => simp [Nat.mod_one]
    | succ K ih => rw [sum_range_succ, ← ih, Nat.mod_pow_succ]; ring
  intro K h
  rw [← key, Nat.mod_eq_of_lt h]

theorem conv_sum (X : ℕ) (a b : ℕ → ℕ) (n k : ℕ) : (∑ i ∈ range n, a i * X ^ i) * (∑ j ∈ range k, b j * X ^ j)
    = ∑ s ∈ range (n + k), (∑ i ∈ range n, if i ≤ s ∧ s - i < k then a i * b (s - i) else 0) * X ^ s := by
  have h1 : ∀ s ∈ range (n + k), (∑ i ∈ range n, if i ≤ s ∧ s - i < k then a i * b (s - i) else 0) * X ^ s
      = ∑ i ∈ range n, if i ≤ s ∧ s - i < k then a i * b (s - i) * X ^ s else 0 := by
    intro s _; rw [sum_mul]; exact sum_congr rfl fun i _ => by split_ifs <;> simp
  rw [sum_congr rfl h1, sum_comm, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  rw [mul_sum, ← sum_filter]
  refine sum_bij' (fun j _ => i + j) (fun s _ => s - i) ?_ ?_ ?_ ?_ ?_
  · intro j hj; have := mem_range.1 hj; simp only [mem_filter, mem_range]; omega
  · intro s hs; simp only [mem_filter, mem_range] at hs ⊢; omega
  · intro j _; simp
  · intro s hs; simp only [mem_filter, mem_range] at hs; omega
  · intro j _; simp only [Nat.add_sub_cancel_left]; ring

/-- the digit `s` of a product of packed words -/
theorem digit_mul {X : ℕ} (hX : 0 < X) (q t : ℕ → ℕ) (n k s A T : ℕ) (hs : s < n + k) (hks : s < k) (hq : ∑ i ∈ range n, q i ≤ A)
    (ht : ∀ j ≤ s, t j ≤ T) (hAT : A * T < X) :
    ((∑ i ∈ range n, q i * X ^ i) * (∑ j ∈ range k, t j * X ^ j)) / X ^ s % X = ∑ i ∈ range n, if i ≤ s then q i * t (s - i) else 0 := by
  rw [conv_sum, digit_sum hX _ _ _ hs]
  · refine sum_congr rfl fun i _ => ?_
    by_cases h : i ≤ s
    · rw [if_pos ⟨h, by omega⟩, if_pos h]
    · rw [if_neg (by tauto), if_neg h]
  · intro r hr
    refine lt_of_le_of_lt ?_ hAT
    refine le_trans ?_ (Nat.mul_le_mul_right T hq)
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    split_ifs with h
    · exact Nat.mul_le_mul_left _ (ht _ (by omega))
    · exact Nat.zero_le _
end SigmaFourteen.PartB
