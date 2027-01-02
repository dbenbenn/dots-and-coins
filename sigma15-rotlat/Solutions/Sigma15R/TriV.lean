import Solutions.Sigma15R.Far
import Solutions.Sigma15.Cell
/-! # The pair term with a far side is at most the bound `nb` of each of its sides -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.FarR
open MeasureTheory SigmaFourteen Finset SigmaFifteen SigmaFifteen.One

theorem κ_pos : 0 < κ := by unfold κ; positivity
theorem band_one {l : ℕ} {y : PQ} (hy : y ∈ Band b15 l) : 1 ≤ nsq y := by
  have : (0 : ℝ) ≤ l / 36 := by positivity
  have h := hy.2.1; unfold b15 at h; linarith

/-- products of `D` and `N` have a nonnegative mean -/
theorem mean2_nonneg (i j : Fin 2) (l : ℕ) (r s θ : ℝ) : 0 ≤ mean2 (fDN i) (fDN j) (Band b15 l) r s θ := by
  unfold mean2
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by positivity) fun α _ => ?_)
  exact setIntegral_nonneg (measurableSet_Band _ _) fun y hy => mul_nonneg (fDN_mem (band_one hy)).1 (fDN_mem (band_one hy)).1

theorem avg_mono {F G : ℝ → ℝ} {m m' : ℝ} (h : HasAvg F m) (h' : HasAvg G m') (hc : ∀ α, F α ≤ G α) : m ≤ m' := by
  have := (h.add (h'.mul (-1))).le (c := 0) fun α => by linarith [hc α]
  linarith

/-- the mean of `N N'` is at most the mean of `N` -/
theorem mean2_le (l : ℕ) (r s θ : ℝ) : mean2 (fDN 1) (fDN 1) (Band b15 l) r s θ ≤ mean1 fN (Band b15 l) r := by
  have e : fDN 1 = fN := by ext x y; simp [fDN]
  rw [e]
  have a := hasAvg_Pr good_fN good_fN (Band_subset b15 l) r s 0 θ
  have b := hasAvg_one good_fN (Band_subset b15 l) r 0
  rw [sub_zero] at a
  refine avg_mono a b fun α => ?_
  refine setIntegral_mono_on (good_fN.integrableOn_mul good_fN (Band_subset b15 l) _ _) (good_fN.integrableOn (Band_subset b15 l) _) (measurableSet_Band _ _) fun y _ => ?_
  have h1 : 0 ≤ fN (circ r (α + 0)) y := by unfold fN; split_ifs <;> norm_num
  have h2 : fN (circ s (α + θ)) y ≤ 1 := by unfold fN; split_ifs <;> norm_num
  exact mul_le_of_le_one_right h1 h2

/-- the signs of the coefficients of the first three bands -/
theorem q15_sign : ∀ l < 3, 0 ≤ (q15 l).K 0 0 ∧ 0 ≤ (q15 l).K 0 1 ∧ 0 ≤ (q15 l).K 1 0 ∧ (q15 l).K 1 1 ≤ 0 := by
  intro l hl
  have h := q15_K l (by omega)
  rw [h, h, h, h]
  interval_cases l <;> norm_num [kI]

theorem v3_swap (r s θ : ℝ) : v3 s r θ = v3 r s θ := by unfold v3; rw [Vterm_swap]

/-- **a pair term is at most the bound of the first side** -/
theorem v3_le (r s θ : ℝ) : v3 r s θ ≤ nb r := by
  unfold v3 nb Vterm
  rw [← mul_neg, ← sum_neg_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun l hl => ?_) κ_pos.le
  obtain ⟨a, b, c, d⟩ := q15_sign l (mem_range.1 hl)
  have m := mean2_nonneg (l := l) (r := r) (s := s) (θ := θ)
  have u := mul_le_mul_of_nonneg_left (mean2_le l r s θ) (neg_nonneg.2 d)
  rw [abs_of_nonpos d]
  simp only [Fin.sum_univ_two]
  linarith [mul_nonneg a (m 0 0), mul_nonneg b (m 0 1), mul_nonneg c (m 1 0)]
theorem v3_le' (r s θ : ℝ) : v3 r s θ ≤ nb s := by rw [← v3_swap]; exact v3_le s r θ
/-- **and at most the mean of the two** -/
theorem v3_le_half (r s θ : ℝ) : v3 r s θ ≤ (nb r + nb s) / 2 := by linarith [v3_le r s θ, v3_le' r s θ]
end SigmaFifteen.FarR
#print axioms SigmaFifteen.FarR.v3_le_half
