import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
/-! Part B5: the third-order Taylor polynomial of the Chebyshev polynomials with explicit remainders. -/
namespace SigmaFourteen.PartB
open Polynomial Set

theorem nonpos_step (f f' : ℝ → ℝ) (h : ∀ t, HasDerivAt f (f' t) t) (h0 : f 0 ≤ 0) (h1 : ∀ t ∈ Icc (0:ℝ) 1, f' t ≤ 0) :
    ∀ t ∈ Icc (0:ℝ) 1, f t ≤ 0 := by
  have ha : AntitoneOn f (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) (fun t _ => (h t).continuousAt.continuousWithinAt)
      (fun t _ => (h t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [(h t).deriv]; exact h1 t (interior_subset ht)
  intro t ht
  exact (ha (left_mem_Icc.2 zero_le_one) ht ht.1).trans h0

theorem taylor_le (f : ℕ → ℝ → ℝ) (h : ∀ k t, HasDerivAt (f k) (f (k + 1) t) t) (K : ℝ) (hK : ∀ t ∈ Icc (0:ℝ) 1, f 4 t ≤ K) :
    f 0 1 ≤ f 0 0 + f 1 0 + f 2 0 / 2 + f 3 0 / 6 + K / 24 := by
  have e3 := nonpos_step (fun t => f 3 t - f 3 0 - K * t) (fun t => f 4 t - K)
    (fun t => by simpa using ((h 3 t).sub_const (f 3 0)).fun_sub ((hasDerivAt_id t).const_mul K)) (by simp)
    (fun t ht => by linarith [hK t ht])
  have e2 := nonpos_step (fun t => f 2 t - f 2 0 - f 3 0 * t - K * t ^ 2 / 2) (fun t => f 3 t - f 3 0 - K * t)
    (fun t => by
      refine HasDerivAt.congr_deriv (((h 2 t).sub_const (f 2 0)).fun_sub ((hasDerivAt_id t).const_mul (f 3 0)) |>.fun_sub (((hasDerivAt_pow 2 t).const_mul K).div_const 2)) ?_
      push_cast; ring) (by simp) e3
  have e1 := nonpos_step (fun t => f 1 t - f 1 0 - f 2 0 * t - f 3 0 * t ^ 2 / 2 - K * t ^ 3 / 6) (fun t => f 2 t - f 2 0 - f 3 0 * t - K * t ^ 2 / 2)
    (fun t => by
      refine HasDerivAt.congr_deriv ((((h 1 t).sub_const (f 1 0)).fun_sub ((hasDerivAt_id t).const_mul (f 2 0)) |>.fun_sub (((hasDerivAt_pow 2 t).const_mul (f 3 0)).div_const 2)).fun_sub
        (((hasDerivAt_pow 3 t).const_mul K).div_const 6)) ?_
      push_cast; ring) (by simp) e2
  have e0 := nonpos_step (fun t => f 0 t - f 0 0 - f 1 0 * t - f 2 0 * t ^ 2 / 2 - f 3 0 * t ^ 3 / 6 - K * t ^ 4 / 24)
    (fun t => f 1 t - f 1 0 - f 2 0 * t - f 3 0 * t ^ 2 / 2 - K * t ^ 3 / 6)
    (fun t => by
      refine HasDerivAt.congr_deriv (((((h 0 t).sub_const (f 0 0)).fun_sub ((hasDerivAt_id t).const_mul (f 1 0)) |>.fun_sub (((hasDerivAt_pow 2 t).const_mul (f 2 0)).div_const 2)).fun_sub
        (((hasDerivAt_pow 3 t).const_mul (f 3 0)).div_const 6)).fun_sub (((hasDerivAt_pow 4 t).const_mul K).div_const 24)) ?_
      push_cast; ring) (by simp) e1
  have := e0 1 ⟨zero_le_one, le_rfl⟩
  norm_num at this ⊢; linarith

/-- the derivatives of the Chebyshev polynomials -/
noncomputable def DT (m k : ℕ) (u : ℝ) : ℝ := (derivative^[k] (Chebyshev.T ℝ (m : ℤ))).eval u

theorem DT_hasDeriv (m k : ℕ) (u : ℝ) : HasDerivAt (DT m k) (DT m (k + 1) u) u := by
  unfold DT; rw [Function.iterate_succ_apply']; exact Polynomial.hasDerivAt _ u

theorem DT_taylor (m : ℕ) (c d K : ℝ) (hK : ∀ t ∈ Icc (0:ℝ) 1, |DT m 4 (c + t * d)| ≤ K) :
    |DT m 0 (c + d) - (DT m 0 c + DT m 1 c * d + DT m 2 c * d ^ 2 / 2 + DT m 3 c * d ^ 3 / 6)| ≤ K * d ^ 4 / 24 := by
  have key : ∀ s : ℝ, s = 1 ∨ s = -1 → s * DT m 0 (c + d) ≤ s * (DT m 0 c + DT m 1 c * d + DT m 2 c * d ^ 2 / 2 + DT m 3 c * d ^ 3 / 6) + K * d ^ 4 / 24 := by
    intro s hs
    have := taylor_le (fun k t => s * (d ^ k * DT m k (c + t * d))) (fun k t => by
      have h1 : HasDerivAt (fun t : ℝ => c + t * d) d t := by simpa using ((hasDerivAt_id t).mul_const d).const_add c
      have h2 := (DT_hasDeriv m k (c + t * d)).scomp t h1
      refine HasDerivAt.congr_deriv ((h2.const_mul (d ^ k)).const_mul s) ?_
      simp only [smul_eq_mul, pow_succ]; ring) (K * d ^ 4) (fun t ht => by
      have h1 := abs_le.1 (hK t ht); have h2 : 0 ≤ d ^ 4 := by positivity
      rcases hs with rfl | rfl <;> nlinarith [h1.1, h1.2])
    simp only [pow_zero, one_mul, zero_mul, add_zero, pow_one] at this
    refine this.trans (le_of_eq ?_); ring
  rw [abs_le]; constructor
  · have := key (-1) (Or.inr rfl); linarith
  · have := key 1 (Or.inl rfl); linarith

/-- the bound at `1` -/
theorem DT4_le (m : ℕ) (u : ℝ) (hu : |u| ≤ 1) : |DT m 4 u| ≤ (m:ℝ) ^ 2 * (m ^ 2 - 1) * (m ^ 2 - 4) * (m ^ 2 - 9) / 105 := by
  refine (Chebyshev.abs_iterate_derivative_T_real_le m 4 hu).trans (le_of_eq ?_)
  have := Chebyshev.iterate_derivative_T_eval_one (R := ℝ) m 4
  simp only [Finset.prod_range_succ, Finset.prod_range_zero] at this
  push_cast at this
  linarith

theorem DT0_le (m : ℕ) (u : ℝ) (hu : |u| ≤ 1) : |DT m 0 u| ≤ 1 := Chebyshev.abs_eval_T_real_le_one m hu

/-- the bounds away from `±1` -/
theorem DT4_loc (m : ℕ) (u s : ℝ) (hs : 0 < s) (hu : s ^ 2 ≤ 1 - u ^ 2) :
    |DT m 4 u| * s ^ 7 ≤ (m:ℝ) ^ 4 * s ^ 3 + 6 * m ^ 3 * s ^ 2 + 15 * m ^ 2 * s + 15 * m := by
  have hu1 : |u| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg s])
  have hs1 : s ≤ 1 := by nlinarith [sq_nonneg u]
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have rcu : ∀ k : ℕ, (k:ℝ) ≤ m → s ^ 2 * |DT m (k + 2) u| ≤ (2 * k + 1) * |DT m (k + 1) u| + m ^ 2 * |DT m k u| := by
    intro k hk
    have h := Chebyshev.one_sub_X_sq_mul_iterate_derivative_T_eval (R := ℝ) m k u
    push_cast at h
    change (1 - u ^ 2) * DT m (k + 2) u = (2 * k + 1) * u * DT m (k + 1) u - (m ^ 2 - k ^ 2) * DT m k u at h
    have h0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have h1 : s ^ 2 * |DT m (k + 2) u| ≤ |(1 - u ^ 2) * DT m (k + 2) u| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hu.trans (le_abs_self _)) (abs_nonneg _)
    refine h1.trans ?_
    rw [h]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * k + 1)]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hu1) (abs_nonneg _)
    · rw [abs_mul, abs_of_nonneg (by nlinarith : (0:ℝ) ≤ (m:ℝ) ^ 2 - k ^ 2)]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)
  have h1 : |DT m 1 u| * s ≤ m := by
    have hcos := Real.cos_arccos (abs_le.1 hu1).1 (abs_le.1 hu1).2
    have hsin : s ≤ Real.sin (Real.arccos u) := by
      rw [Real.sin_arccos]; exact Real.le_sqrt_of_sq_le hu
    have h2 : HasDerivAt (fun x => DT m 0 (Real.cos x)) (DT m 1 u * -Real.sin (Real.arccos u)) (Real.arccos u) := by
      have := (DT_hasDeriv m 0 (Real.cos (Real.arccos u))).comp (Real.arccos u) (Real.hasDerivAt_cos (Real.arccos u))
      rw [hcos] at this; exact this
    have h3 : (fun x => DT m 0 (Real.cos x)) = fun x => Real.cos (m * x) := by
      funext x; unfold DT; simp only [Function.iterate_zero, id]
      have := Chebyshev.T_real_cos x (m:ℤ); push_cast at this; exact this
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
  have h0 := DT0_le m u hu1
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · -- degree at most one
    have hz : DT m 4 u = 0 := by
      unfold DT
      interval_cases m <;> simp [Function.iterate_succ_apply']
    rw [hz]; simp only [abs_zero, zero_mul]; positivity
  have hm2' : (2:ℝ) ≤ m := by exact_mod_cast hm2
  have r0 := rcu 0 (by push_cast; linarith)
  have r1 := rcu 1 (by push_cast; linarith)
  have r2 := rcu 2 (by push_cast; linarith)
  norm_num at r0 r1 r2
  set a1 := |DT m 1 u|; set a2 := |DT m 2 u|; set a3 := |DT m 3 u|; set a4 := |DT m 4 u|; set a0 := |DT m 0 u|
  have p2 : s ^ 3 * a2 ≤ m + m ^ 2 * s := by
    have := mul_le_mul_of_nonneg_left r0 hs.le
    have h7 : (m:ℝ) ^ 2 * a0 * s ≤ m ^ 2 * 1 * s := by gcongr
    linarith
  have p3 : s ^ 5 * a3 ≤ 3 * (m + m ^ 2 * s) + m ^ 3 * s ^ 2 := by
    have := mul_le_mul_of_nonneg_left r1 (by positivity : 0 ≤ s ^ 3)
    have h7 : (m:ℝ) ^ 2 * s ^ 2 * (a1 * s) ≤ m ^ 2 * s ^ 2 * m := by gcongr
    linarith
  have := mul_le_mul_of_nonneg_left r2 (by positivity : 0 ≤ s ^ 5)
  have h7 : (m:ℝ) ^ 2 * s ^ 2 * (s ^ 3 * a2) ≤ m ^ 2 * s ^ 2 * (m + m ^ 2 * s) := by gcongr
  linarith
end SigmaFourteen.PartB
