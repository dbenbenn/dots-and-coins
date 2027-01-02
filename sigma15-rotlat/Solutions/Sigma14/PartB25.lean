import Solutions.Sigma14.PartB24
import Mathlib.Analysis.Convex.Deriv
/-! Part B25: soundness of the bounds of the caps. -/
namespace SigmaFourteen.PartB
open Finset

theorem DT2_le (m : ℕ) (u : ℝ) (hu : |u| ≤ 1) : |DT m 2 u| ≤ (m:ℝ) ^ 2 * (m ^ 2 - 1) / 3 := by
  refine (Polynomial.Chebyshev.abs_iterate_derivative_T_real_le m 2 hu).trans (le_of_eq ?_)
  have := Polynomial.Chebyshev.iterate_derivative_T_eval_one (R := ℝ) m 2
  simp only [Finset.prod_range_succ, Finset.prod_range_zero] at this
  push_cast at this
  linarith

theorem DT2_loc (m : ℕ) (u s : ℝ) (hs : 0 < s) (hu : s ^ 2 ≤ 1 - u ^ 2) : |DT m 2 u| * s ^ 3 ≤ m + (m:ℝ) ^ 2 * s := by
  have hu1 : |u| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg s])
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have h1 : |DT m 1 u| * s ≤ m := by
    have hcos := Real.cos_arccos (abs_le.1 hu1).1 (abs_le.1 hu1).2
    have hsin : s ≤ Real.sin (Real.arccos u) := by
      rw [Real.sin_arccos]; exact Real.le_sqrt_of_sq_le hu
    have h2 : HasDerivAt (fun x => DT m 0 (Real.cos x)) (DT m 1 u * -Real.sin (Real.arccos u)) (Real.arccos u) := by
      have := (DT_hasDeriv m 0 (Real.cos (Real.arccos u))).comp (Real.arccos u) (Real.hasDerivAt_cos (Real.arccos u))
      rw [hcos] at this; exact this
    have h3 : (fun x => DT m 0 (Real.cos x)) = fun x => Real.cos (m * x) := by
      funext x; unfold DT; simp only [Function.iterate_zero, id]
      have := Polynomial.Chebyshev.T_real_cos x (m:ℤ); push_cast at this; exact this
    rw [h3] at h2
    have h4 : HasDerivAt (fun x : ℝ => Real.cos (m * x)) (-Real.sin (m * Real.arccos u) * m) (Real.arccos u) := by
      have := (Real.hasDerivAt_cos ((m:ℝ) * id (Real.arccos u))).comp (Real.arccos u) ((hasDerivAt_id (Real.arccos u)).const_mul (m:ℝ))
      refine HasDerivAt.congr_deriv this ?_
      simp
    have h5 := h2.unique h4
    have h6 : |DT m 1 u| * Real.sin (Real.arccos u) = |Real.sin (m * Real.arccos u)| * m := by
      have := congrArg abs h5
      rw [abs_mul, abs_mul, abs_neg, abs_neg, abs_of_nonneg hm, abs_of_nonneg (hs.le.trans hsin)] at this
      exact this
    calc |DT m 1 u| * s ≤ |DT m 1 u| * Real.sin (Real.arccos u) := mul_le_mul_of_nonneg_left hsin (abs_nonneg _)
      _ = _ := h6
      _ ≤ 1 * m := mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) hm
      _ = m := one_mul _
  have h := Polynomial.Chebyshev.one_sub_X_sq_mul_iterate_derivative_T_eval (R := ℝ) m 0 u
  push_cast at h
  change (1 - u ^ 2) * DT m 2 u = (2 * 0 + 1) * u * DT m 1 u - (m ^ 2 - 0 ^ 2) * DT m 0 u at h
  have r0 : s ^ 2 * |DT m 2 u| ≤ |DT m 1 u| + m ^ 2 := by
    have a : s ^ 2 * |DT m 2 u| ≤ |(1 - u ^ 2) * DT m 2 u| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hu.trans (le_abs_self _)) (abs_nonneg _)
    refine a.trans ?_
    rw [h]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      refine mul_le_of_le_one_left (abs_nonneg _) ?_
      rw [show (2 * 0 + 1 : ℝ) * u = u by ring]; exact hu1
    · rw [abs_mul, show ((m:ℝ) ^ 2 - 0 ^ 2) = m ^ 2 by ring, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (DT0_le m u hu1)
  have := mul_le_mul_of_nonneg_left r0 hs.le
  linarith

/-- the chord bound -/
theorem chord_le (f f' f'' : ℝ → ℝ) (h1 : ∀ x, HasDerivAt f (f' x) x) (h2 : ∀ x, HasDerivAt f' (f'' x) x) {a b K : ℝ} (hK : ∀ x ∈ Set.Icc a b, |f'' x| ≤ K)
    {u : ℝ} (ha : a ≤ u) (hb : u ≤ b) : f u ≤ max (f a) (f b) + K * (b - a) ^ 2 / 8 := by
  set g : ℝ → ℝ := fun x => f x + K / 2 * (x - (a + b) / 2) ^ 2
  have g1 : ∀ x, HasDerivAt g (f' x + K * (x - (a + b) / 2)) x := fun x => by
    refine HasDerivAt.congr_deriv ((h1 x).add ((((hasDerivAt_id x).sub_const ((a + b) / 2)).pow 2).const_mul (K / 2))) ?_
    simp; ring
  have g2 : ∀ x, HasDerivAt (fun x => f' x + K * (x - (a + b) / 2)) (f'' x + K) x := fun x => by
    refine HasDerivAt.congr_deriv ((h2 x).add (((hasDerivAt_id x).sub_const ((a + b) / 2)).const_mul K)) ?_
    simp
  have cv : ConvexOn ℝ (Set.Icc a b) g := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc a b) (fun x _ => (g1 x).continuousAt.continuousWithinAt) (f' := fun x => f' x + K * (x - (a + b) / 2)) (f'' := fun x => f'' x + K)
      (fun x _ => (g1 x).hasDerivWithinAt) (fun x _ => (g2 x).hasDerivWithinAt) fun x hx => ?_
    have := (abs_le.1 (hK x (interior_subset hx))).1; linarith
  have hab := ha.trans hb
  have h := cv.le_max_of_mem_Icc (Set.left_mem_Icc.2 hab) (Set.right_mem_Icc.2 hab) ⟨ha, hb⟩
  have ea : g a = f a + K * (b - a) ^ 2 / 8 := by simp only [g]; ring
  have eb : g b = f b + K * (b - a) ^ 2 / 8 := by simp only [g]; ring
  rw [ea, eb, max_add_add_right] at h
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK a (Set.left_mem_Icc.2 hab))
  have : f u ≤ g u := by simp only [g]; nlinarith [mul_nonneg hK0 (sq_nonneg (u - (a + b) / 2))]
  exact this.trans h

/-- grid point `t` -/
noncomputable def cg (TG : TabF) (t : ℕ) : ℝ := (cbF TG t : ℝ) / 2 ^ 30 - 1

theorem cellok_sound {PD p : ℕ} {TG : TabF} {t : ℕ} (h : cellok PD (cbF TG t) (cbF TG (t + 1)) p = true) (h31 : cbF TG t ≤ 2 ^ 31) :
    cg TG (t + 1) ≤ cg TG t ∧ ∀ m < 33, 4 ≤ lan PD m ∧ ∀ u : ℝ, cg TG (t + 1) ≤ u → u ≤ cg TG t →
      |DT m 2 u| * (cg TG t - cg TG (t + 1)) ^ 2 / 8 ≤ ((lan PD m : ℝ) - 4) / 2 ^ 23 := by
  obtain ⟨h1, h⟩ := and'_iff.1 h
  obtain ⟨h2, h⟩ := and'_iff.1 h
  obtain ⟨h3, h4⟩ := and'_iff.1 h
  have h1 : cbF TG (t + 1) ≤ cbF TG t := Nat.le_of_ble_eq_true h1
  have h2 : 68719476736 * (p * p) + absd (cbF TG t) 1073741824 * absd (cbF TG t) 1073741824 ≤ 1152921504606846976 := Nat.le_of_ble_eq_true h2
  have h3 : 68719476736 * (p * p) + absd (cbF TG (t + 1)) 1073741824 * absd (cbF TG (t + 1)) 1073741824 ≤ 1152921504606846976 := Nat.le_of_ble_eq_true h3
  unfold cg
  generalize cbF TG t = c at *
  generalize cbF TG (t + 1) = c' at *
  have h1' : (c':ℝ) ≤ c := by exact_mod_cast h1
  have h31' : (c:ℝ) ≤ 2 ^ 31 := by exact_mod_cast h31
  have h0' : (0:ℝ) ≤ c' := Nat.cast_nonneg _
  have h2' : (68719476736 * (p * p) : ℝ) + (c - 1073741824) ^ 2 ≤ 1152921504606846976 := by
    have e := absd_eq c 1073741824; push_cast at e
    rw [← sq_abs, ← e, sq]; exact_mod_cast h2
  have h3' : (68719476736 * (p * p) : ℝ) + (c' - 1073741824) ^ 2 ≤ 1152921504606846976 := by
    have e := absd_eq c' 1073741824; push_cast at e
    rw [← sq_abs, ← e, sq]; exact_mod_cast h3
  refine ⟨by linarith, fun m hm => ?_⟩
  have h5 := allB_iff h4 m hm
  set w := lan PD m
  have ed : (((c - c') * (c - c') : ℕ) : ℝ) = ((c:ℝ) - c') ^ 2 := by rw [Nat.cast_mul, Nat.cast_sub h1]; ring
  rcases or'_iff.1 h5 with h5 | h5
  · have h5 : 8388608 * (m * m * (m * m - 1) * ((c - c') * (c - c'))) + 110680464442257309696 ≤ 27670116110564327424 * w := Nat.le_of_ble_eq_true h5
    have w4 : 4 ≤ w := by omega
    refine ⟨w4, fun u u0 u1 => ?_⟩
    have e : ((m * m * (m * m - 1) : ℕ) : ℝ) = (m:ℝ) ^ 2 * (m ^ 2 - 1) := by
      rcases Nat.eq_zero_or_pos m with rfl | hp
      · simp
      · rw [Nat.cast_mul, Nat.cast_sub (Nat.mul_pos hp hp)]; push_cast; ring
    have h5 : 8388608 * (((m * m * (m * m - 1) : ℕ) : ℝ) * (((c - c') * (c - c') : ℕ) : ℝ)) + 110680464442257309696 ≤ 27670116110564327424 * w := by exact_mod_cast h5
    rw [e, ed] at h5
    have B := DT2_le m u (by rw [abs_le]; constructor <;> linarith)
    have := mul_le_mul_of_nonneg_right B (sq_nonneg ((c:ℝ) - c'))
    have e2 : |DT m 2 u| * ((c:ℝ) / 2 ^ 30 - 1 - (c' / 2 ^ 30 - 1)) ^ 2 / 8 = |DT m 2 u| * ((c:ℝ) - c') ^ 2 / 2 ^ 63 := by ring
    rw [e2, div_le_div_iff₀ (by norm_num) (by norm_num)]
    linarith
  · obtain ⟨h6, h5⟩ := and'_iff.1 h5
    have h6 : 0 < p := Nat.le_of_ble_eq_true h6
    have h5 : 140737488355328 * ((m * 4096 + m * m * p) * ((c - c') * (c - c'))) + 36893488147419103232 * (p * p * p) ≤ 9223372036854775808 * (p * p * p) * w := Nat.le_of_ble_eq_true h5
    have p3 : 0 < p * p * p := by positivity
    have w4 : 4 ≤ w := by
      by_contra hlt
      have : (p * p * p) * w ≤ (p * p * p) * 3 := Nat.mul_le_mul_left _ (by omega)
      have a : 36893488147419103232 * (p * p * p) ≤ 9223372036854775808 * ((p * p * p) * w) := by
        rw [← mul_assoc 9223372036854775808]; exact (Nat.le_add_left _ _).trans h5
      generalize (p * p * p) * w = V at *
      generalize p * p * p = P at *
      omega
    refine ⟨w4, fun u u0 u1 => ?_⟩
    have h5 : (140737488355328 * ((m * 4096 + m * m * p) * (((c - c') * (c - c') : ℕ) : ℝ)) + 36893488147419103232 * (p * p * p) : ℝ) ≤ 9223372036854775808 * (p * p * p) * w := by exact_mod_cast h5
    rw [ed] at h5
    have p0 : (0:ℝ) < p := by exact_mod_cast h6
    have hs : ((p:ℝ) / 4096) ^ 2 ≤ 1 - u ^ 2 := by
      have a : (u * 2 ^ 30) ^ 2 ≤ max (((c:ℝ) - 1073741824) ^ 2) (((c':ℝ) - 1073741824) ^ 2) := by
        rcases le_total 0 u with g | g
        · refine le_max_of_le_left (pow_le_pow_left₀ (by positivity) (by linarith) 2)
        · refine le_max_of_le_right ?_
          rw [← neg_sq, ← neg_sq ((c':ℝ) - 1073741824)]
          exact pow_le_pow_left₀ (by linarith) (by linarith) 2
      have : (68719476736 * (p * p) : ℝ) + (u * 2 ^ 30) ^ 2 ≤ 1152921504606846976 := by
        rcases max_cases (((c:ℝ) - 1073741824) ^ 2) (((c':ℝ) - 1073741824) ^ 2) with ⟨g, -⟩ | ⟨g, -⟩ <;> rw [g] at a <;> linarith
      linarith
    have B := DT2_loc m u (p / 4096) (by positivity) hs
    have e2 : |DT m 2 u| * ((c:ℝ) / 2 ^ 30 - 1 - (c' / 2 ^ 30 - 1)) ^ 2 / 8 = |DT m 2 u| * ((c:ℝ) - c') ^ 2 / 2 ^ 63 := by ring
    rw [e2, div_le_div_iff₀ (by norm_num) (by norm_num)]
    have p3' : (0:ℝ) < p ^ 3 := by positivity
    refine le_of_mul_le_mul_right ?_ p3'
    have B' := mul_le_mul_of_nonneg_right B (by positivity : 0 ≤ 2 ^ 36 * ((c:ℝ) - c') ^ 2)
    linarith
end SigmaFourteen.PartB
