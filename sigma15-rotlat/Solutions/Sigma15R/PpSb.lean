import Solutions.Sigma15R.PpSa
/-! # Polynomial side: sums in machine integers, and one stage in complex numbers -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.FarR.Pair.Pp
open Finset

theorem dot2_eq (A B C D : Array Int64) : ∀ (n oa oc : ℕ) (z : ℤ), dot2 A B C D oa oc n (Int64.ofInt z) =
    Int64.ofInt (z + ∑ i ∈ range n, (A[oa + i]!.toInt * C[oc + i]!.toInt + B[oa + i]!.toInt * D[oc + i]!.toInt))
  | 0, _, _, z => by simp [dot2]
  | n + 1, oa, oc, z => by
    unfold dot2
    have e : A[oa]! * C[oc]! + B[oa]! * D[oc]! = Int64.ofInt (A[oa]!.toInt * C[oc]!.toInt + B[oa]!.toInt * D[oc]!.toInt) := by
      simp only [Int64.ofInt_add, Int64.ofInt_mul, Int64.ofInt_toInt]
    rw [e, ← Int64.ofInt_add, dot2_eq A B C D n, sum_range_succ']
    congr 1
    have q : ∑ i ∈ range n, (A[oa + 1 + i]!.toInt * C[oc + 1 + i]!.toInt + B[oa + 1 + i]!.toInt * D[oc + 1 + i]!.toInt) = ∑ i ∈ range n, (A[oa + (i + 1)]!.toInt * C[oc + (i + 1)]!.toInt + B[oa + (i + 1)]!.toInt * D[oc + (i + 1)]!.toInt) :=
      sum_congr rfl fun i _ => by rw [show oa + 1 + i = oa + (i + 1) by ring, show oc + 1 + i = oc + (i + 1) by ring]
    rw [q, add_zero, add_zero]; ring
theorem absS_eq (A B : Array Int64) : ∀ (n o s : ℕ), absS A B o n s = s + ∑ i ∈ range n, (A[o + i]!.toInt.natAbs + B[o + i]!.toInt.natAbs)
  | 0, _, _ => by simp [absS]
  | n + 1, o, s => by
    unfold absS; rw [absS_eq A B n, sum_range_succ']
    have q : ∑ i ∈ range n, (A[o + 1 + i]!.toInt.natAbs + B[o + 1 + i]!.toInt.natAbs) = ∑ i ∈ range n, (A[o + (i + 1)]!.toInt.natAbs + B[o + (i + 1)]!.toInt.natAbs) :=
      sum_congr rfl fun i _ => by rw [show o + 1 + i = o + (i + 1) by ring]
    rw [q, add_zero]; ring

theorem dot_bound {A B C D : Array Int64} {oa oc n : ℕ} (h : lim A B oa n = true) (hC : ∀ i < n, |C[oc + i]!.toInt| ≤ 67108865) (hD : ∀ i < n, |D[oc + i]!.toInt| ≤ 67108865) :
    |∑ i ∈ range n, (A[oa + i]!.toInt * C[oc + i]!.toInt + B[oa + i]!.toInt * D[oc + i]!.toInt)| ≤ 137438949376 * 67108865 := by
  unfold lim at h; rw [decide_eq_true_iff, absS_eq, zero_add] at h
  have h : ∑ i ∈ range n, (|A[oa + i]!.toInt| + |B[oa + i]!.toInt|) ≤ 137438949376 := by
    have : ((∑ i ∈ range n, (A[oa + i]!.toInt.natAbs + B[oa + i]!.toInt.natAbs) : ℕ) : ℤ) ≤ (137438949376 : ℕ) := by exact_mod_cast h
    push_cast at this; exact this
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (sum_le_sum fun i hi => ?_) ((sum_mul _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right h (by norm_num)))
  have hi := mem_range.1 hi
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hC i hi) (abs_nonneg _)) (mul_le_mul_of_nonneg_left (hD i hi) (abs_nonneg _))

theorem rs_near {s : ℕ} (h0 : 0 < s) (h1 : s ≤ 31) {S : ℤ} (hS : |S| ≤ 137438949376 * 67108865) : |((rs s (Int64.ofInt S)).toInt : ℝ) * 2 ^ s - S| ≤ 2 ^ s / 2 := by
  have p : (2 : ℤ) ^ s = 2 * 2 ^ (s - 1) := by rw [← pow_succ']; congr 1; omega
  have p1 : (2 : ℤ) ^ (s - 1) ≤ 2 ^ 30 := pow_le_pow_right₀ (by norm_num) (by omega)
  have p0 : (0 : ℤ) < 2 ^ (s - 1) := by positivity
  have hS := abs_le.1 hS
  have e : (1 <<< Int64.ofNat (s - 1) : Int64) = Int64.ofInt (2 ^ (s - 1)) := by interval_cases s <;> decide
  unfold rs; rw [e, ← Int64.ofInt_add, SigmaFifteen.Sx.I.shr_t _ _ (by omega), ofInt_toInt' (by rw [abs_lt]; norm_num at p1 hS ⊢; constructor <;> linarith [hS.1, hS.2])]
  have q : (0 : ℤ) < 2 ^ s := by positivity
  have a := Int.ediv_mul_le (S + 2 ^ (s - 1)) q.ne'
  have b := Int.lt_ediv_add_one_mul_self (S + 2 ^ (s - 1)) q
  have a : (((S + 2 ^ (s - 1)) / 2 ^ s : ℤ) : ℝ) * 2 ^ s ≤ S + 2 ^ (s - 1) := by exact_mod_cast a
  have b : (S : ℝ) + 2 ^ (s - 1) < (((S + 2 ^ (s - 1)) / 2 ^ s : ℤ) + 1) * 2 ^ s := by exact_mod_cast b
  have p : (2 : ℝ) ^ s = 2 * 2 ^ (s - 1) := by exact_mod_cast p
  rw [abs_le]; constructor <;> nlinarith

/-! ### Complex numbers -/
theorem nrm {z : ℂ} {h : ℝ} (a : |z.re| ≤ h) (b : |z.im| ≤ h) : ‖z‖ ≤ 3 / 2 * h := by
  have h0 := (abs_nonneg _).trans a
  rw [← abs_of_nonneg (by positivity : 0 ≤ 3 / 2 * h), ← abs_of_nonneg (norm_nonneg z)]
  refine abs_le_abs_of_nonneg (norm_nonneg z) ?_ |>.trans le_rfl
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), Complex.sq_norm, Complex.normSq_apply]
  have a := sq_le_sq' (abs_le.1 a).1 (abs_le.1 a).2; have b := sq_le_sq' (abs_le.1 b).1 (abs_le.1 b).2
  nlinarith
/-- the number `A[i] + i B[i]` in units `2^-s` -/
def cx (s : ℕ) (A B : Array Int64) (i : ℕ) : ℂ := ⟨(A[i]!.toInt : ℝ) / 2 ^ s, (B[i]!.toInt : ℝ) / 2 ^ s⟩

/-- **one stage**: the rounded sum of products -/
theorem stage {A B C D N : Array Int64} {oa oc n sv s so : ℕ} (hs0 : 0 < s) (hs1 : s ≤ 31) (hso : so + s = sv + 26) (h : lim A B oa n = true)
    (hC : ∀ i < n, |C[oc + i]!.toInt| ≤ 67108865) (hD : ∀ i < n, |D[oc + i]!.toInt| ≤ 67108865) (hN : ∀ i < n, N[oc + i]!.toInt = -D[oc + i]!.toInt) :
    |((rs s (dot2 A B C N oa oc n 0)).toInt : ℝ) / 2 ^ so - (∑ i ∈ range n, cx sv A B (oa + i) * cx 26 C D (oc + i)).re| ≤ 1 / 2 / 2 ^ so ∧
    |((rs s (dot2 A B D C oa oc n 0)).toInt : ℝ) / 2 ^ so - (∑ i ∈ range n, cx sv A B (oa + i) * cx 26 C D (oc + i)).im| ≤ 1 / 2 / 2 ^ so := by
  have hN' : ∀ i < n, |N[oc + i]!.toInt| ≤ 67108865 := fun i hi => by rw [hN i hi, abs_neg]; exact hD i hi
  have k : ∀ {S : ℤ} {T : ℝ}, |S| ≤ 137438949376 * 67108865 → T = S / 2 ^ (sv + 26) → |((rs s (Int64.ofInt S)).toInt : ℝ) / 2 ^ so - T| ≤ 1 / 2 / 2 ^ so := fun {S T} h e => by
    have := rs_near hs0 hs1 h
    rw [e, ← hso, pow_add, show ((rs s (Int64.ofInt S)).toInt : ℝ) / 2 ^ so - S / (2 ^ so * 2 ^ s) = (((rs s (Int64.ofInt S)).toInt : ℝ) * 2 ^ s - S) / (2 ^ so * 2 ^ s) by field_simp, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ so * 2 ^ s),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 2 ^ so)]
  have z : (0 : Int64) = Int64.ofInt 0 := rfl
  constructor
  · rw [z, dot2_eq, zero_add]
    refine k (dot_bound h hC hN') ?_
    rw [Complex.re_sum, Int.cast_sum, sum_div]; refine sum_congr rfl fun i hi => ?_
    rw [hN i (mem_range.1 hi)]; simp only [cx, Complex.mul_re]; push_cast; rw [pow_add]; field_simp; ring
  · rw [z, dot2_eq, zero_add]
    refine k (dot_bound h hD hC) ?_
    rw [Complex.im_sum, Int.cast_sum, sum_div]; refine sum_congr rfl fun i hi => ?_
    simp only [cx, Complex.mul_im]; push_cast; rw [pow_add]; field_simp

/-- errors of the factors -/
theorem sum_est {n : ℕ} {V V' T T' : ℕ → ℂ} {e v : ℕ → ℝ} {q ε : ℝ} (h1 : ∀ i < n, ‖V' i - V i‖ ≤ e i) (h2 : ∀ i < n, ‖T' i‖ ≤ q) (h3 : ∀ i < n, ‖V i‖ ≤ v i) (h4 : ∀ i < n, ‖T' i - T i‖ ≤ ε) :
    ‖∑ i ∈ range n, V' i * T' i - ∑ i ∈ range n, V i * T i‖ ≤ q * ∑ i ∈ range n, e i + ε * ∑ i ∈ range n, v i := by
  rw [← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib]
  refine norm_sum_le_of_le _ fun i hi => ?_
  have hi := mem_range.1 hi
  rw [show V' i * T' i - V i * T i = (V' i - V i) * T' i + V i * (T' i - T i) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, mul_comm q, mul_comm ε]
  exact add_le_add (mul_le_mul (h1 i hi) (h2 i hi) (norm_nonneg _) ((norm_nonneg _).trans (h1 i hi))) (mul_le_mul (h3 i hi) (h4 i hi) (norm_nonneg _) ((norm_nonneg _).trans (h3 i hi)))
end SigmaFifteen.FarR.Pair.Pp
