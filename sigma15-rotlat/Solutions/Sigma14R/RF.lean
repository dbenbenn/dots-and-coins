import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! The mean `J z` of `cos (z cos α)` over the circle (the Bessel function of order `0`): differential equation, power series, and the comparison of `√z J z` with
`a cos z + b sin z` for `z ≥ 188`. -/
set_option autoImplicit false
namespace SigmaFourteen.Rotlat
open MeasureTheory Set Finset

/-! ### Taylor polynomials with explicit remainder -/

theorem abs_le_of_deriv {f g f' g' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x) (f0 : f 0 = 0) (g0 : g 0 = 0)
    (h : ∀ x, 0 ≤ x → |f' x| ≤ g' x) {x : ℝ} (hx : 0 ≤ x) : |f x| ≤ g x := by
  have a : MonotoneOn (fun x => g x - f x) (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun y _ => ((hg y).sub (hf y)).continuousAt.continuousWithinAt)
    (fun y _ => ((hg y).sub (hf y)).differentiableAt.differentiableWithinAt) (fun y hy => by
      rw [interior_Ici] at hy
      have e : deriv (fun x => g x - f x) y = g' y - f' y := ((hg y).sub (hf y)).deriv
      rw [e]; have := (abs_le.1 (h y (le_of_lt hy))).2; linarith)
  have b : MonotoneOn (fun x => g x + f x) (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun y _ => ((hg y).add (hf y)).continuousAt.continuousWithinAt)
    (fun y _ => ((hg y).add (hf y)).differentiableAt.differentiableWithinAt) (fun y hy => by
      rw [interior_Ici] at hy
      have e : deriv (fun x => g x + f x) y = g' y + f' y := ((hg y).add (hf y)).deriv
      rw [e]; have := (abs_le.1 (h y (le_of_lt hy))).1; linarith)
  have a := a (self_mem_Ici) hx hx
  have b := b (self_mem_Ici) hx hx
  simp only [f0, g0] at a b
  rw [abs_le]; constructor <;> linarith

noncomputable def cosT (N : ℕ) (x : ℝ) : ℝ := ∑ n ∈ range N, (-1) ^ n * (x ^ (2 * n) / (2 * n).factorial)
noncomputable def sinT (N : ℕ) (x : ℝ) : ℝ := ∑ n ∈ range N, (-1) ^ n * (x ^ (2 * n + 1) / (2 * n + 1).factorial)

theorem hasDerivAt_pow_fac (n : ℕ) (x : ℝ) : HasDerivAt (fun x : ℝ => x ^ (n + 1) / (n + 1).factorial) (x ^ n / n.factorial) x := by
  have := (hasDerivAt_pow (n + 1) x).div_const ((n + 1).factorial : ℝ)
  refine this.congr_deriv ?_
  rw [Nat.factorial_succ]; push_cast
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  have : (n : ℝ) + 1 ≠ 0 := by positivity
  try simp only [Nat.add_sub_cancel]
  field_simp

theorem hasDerivAt_sinT (N : ℕ) (x : ℝ) : HasDerivAt (sinT N) (cosT N x) x := by
  unfold sinT cosT
  exact HasDerivAt.fun_sum fun n _ => (hasDerivAt_pow_fac (2 * n) x).const_mul _

theorem hasDerivAt_cosT (N : ℕ) (x : ℝ) : HasDerivAt (cosT (N + 1)) (-sinT N x) x := by
  have e : cosT (N + 1) = fun x : ℝ => (∑ n ∈ range N, (-1) ^ (n + 1) * (x ^ (2 * n + 1 + 1) / (2 * n + 1 + 1).factorial)) + 1 := by
    funext x; unfold cosT; rw [sum_range_succ']; simp [mul_add, add_assoc]
  rw [e]
  have := (HasDerivAt.fun_sum (u := range N) fun n _ => (hasDerivAt_pow_fac (2 * n + 1) x).const_mul ((-1 : ℝ) ^ (n + 1))).add_const 1
  refine this.congr_deriv ?_
  unfold sinT; rw [← sum_neg_distrib]; refine sum_congr rfl fun n _ => ?_; rw [pow_succ]; ring

theorem taylor_aux (N : ℕ) : (∀ x : ℝ, 0 ≤ x → |Real.cos x - cosT N x| ≤ x ^ (2 * N) / (2 * N).factorial) ∧
    ∀ x : ℝ, 0 ≤ x → |Real.sin x - sinT N x| ≤ x ^ (2 * N + 1) / (2 * N + 1).factorial := by
  have step : ∀ N, (∀ x : ℝ, 0 ≤ x → |Real.cos x - cosT N x| ≤ x ^ (2 * N) / (2 * N).factorial) →
      ∀ x : ℝ, 0 ≤ x → |Real.sin x - sinT N x| ≤ x ^ (2 * N + 1) / (2 * N + 1).factorial := fun N h x hx =>
    abs_le_of_deriv (f := fun x => Real.sin x - sinT N x) (fun x => (Real.hasDerivAt_sin x).sub (hasDerivAt_sinT N x)) (hasDerivAt_pow_fac (2 * N))
      (by simp [sinT]) (by simp) h hx
  induction N with
  | zero =>
    have h : ∀ x : ℝ, 0 ≤ x → |Real.cos x - cosT 0 x| ≤ x ^ (2 * 0) / (2 * 0).factorial := fun x _ => by simpa [cosT] using Real.abs_cos_le_one x
    exact ⟨h, step 0 h⟩
  | succ N ih =>
    have h : ∀ x : ℝ, 0 ≤ x → |Real.cos x - cosT (N + 1) x| ≤ x ^ (2 * (N + 1)) / (2 * (N + 1)).factorial := fun x hx =>
      abs_le_of_deriv (f := fun x => Real.cos x - cosT (N + 1) x) (fun x => (Real.hasDerivAt_cos x).sub (hasDerivAt_cosT N x)) (hasDerivAt_pow_fac (2 * N + 1))
        (by simp [cosT, sum_range_succ']) (by simp) (fun x hx => by
          have := ih.2 x hx
          rw [show -Real.sin x - -sinT N x = -(Real.sin x - sinT N x) by ring, abs_neg]; exact this) hx
    exact ⟨h, step _ h⟩

theorem cos_taylor (N : ℕ) (x : ℝ) : |Real.cos x - cosT N x| ≤ |x| ^ (2 * N) / (2 * N).factorial := by
  have := (taylor_aux N).1 |x| (abs_nonneg x)
  have e : cosT N |x| = cosT N x := by unfold cosT; simp only [pow_mul, sq_abs]
  rwa [Real.cos_abs, e] at this

theorem sin_taylor (N : ℕ) (x : ℝ) : |Real.sin x - sinT N x| ≤ |x| ^ (2 * N + 1) / (2 * N + 1).factorial := by
  rcases le_total 0 x with h | h
  · simpa [abs_of_nonneg h] using (taylor_aux N).2 x h
  · have := (taylor_aux N).2 (-x) (by linarith)
    have e : sinT N (-x) = -sinT N x := by unfold sinT; rw [← sum_neg_distrib]; refine sum_congr rfl fun n _ => ?_; rw [Odd.neg_pow ⟨n, rfl⟩]; ring
    rw [Real.sin_neg, e, show -Real.sin x - -sinT N x = -(Real.sin x - sinT N x) by ring, abs_neg] at this
    rwa [abs_of_nonpos h]

/-! ### The mean of a wave and its differential equation -/

noncomputable def J (z : ℝ) : ℝ := (2 * Real.pi)⁻¹ * ∫ α in (0:ℝ)..(2 * Real.pi), Real.cos (z * Real.cos α)
noncomputable def J1 (z : ℝ) : ℝ := (2 * Real.pi)⁻¹ * ∫ α in (0:ℝ)..(2 * Real.pi), -(Real.cos α * Real.sin (z * Real.cos α))
noncomputable def J2 (z : ℝ) : ℝ := (2 * Real.pi)⁻¹ * ∫ α in (0:ℝ)..(2 * Real.pi), -(Real.cos α ^ 2 * Real.cos (z * Real.cos α))

theorem hasDerivAt_mean {F F' : ℝ → ℝ → ℝ} (hF : ∀ z, Continuous (F z)) (hF' : ∀ z, Continuous (F' z)) (hd : ∀ z α, HasDerivAt (fun z => F z α) (F' z α) z) (hb : ∀ z α, |F' z α| ≤ 1) (z : ℝ) :
    HasDerivAt (fun z => (2 * Real.pi)⁻¹ * ∫ α in (0:ℝ)..(2 * Real.pi), F z α) ((2 * Real.pi)⁻¹ * ∫ α in (0:ℝ)..(2 * Real.pi), F' z α) z := by
  refine HasDerivAt.const_mul _ ?_
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => 1) (s := univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun z => (hF z).aestronglyMeasurable) ((hF z).intervalIntegrable _ _) (hF' z).aestronglyMeasurable
    (Filter.Eventually.of_forall fun α _ z _ => by simpa using hb z α) (by simp) (Filter.Eventually.of_forall fun α _ z _ => hd z α)).2

theorem hasDerivAt_J (z : ℝ) : HasDerivAt J (J1 z) z := by
  refine hasDerivAt_mean (F := fun z α => Real.cos (z * Real.cos α)) (F' := fun z α => -(Real.cos α * Real.sin (z * Real.cos α))) (fun z => by fun_prop) (fun z => by fun_prop) (fun z α => ?_) (fun z α => ?_) z
  · have := ((hasDerivAt_id z).mul_const (Real.cos α)).cos
    exact this.congr_deriv (by simp; ring)
  · rw [abs_neg, abs_mul]; exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_sin_le_one _)

theorem hasDerivAt_J1 (z : ℝ) : HasDerivAt J1 (J2 z) z := by
  refine hasDerivAt_mean (F := fun z α => -(Real.cos α * Real.sin (z * Real.cos α))) (F' := fun z α => -(Real.cos α ^ 2 * Real.cos (z * Real.cos α))) (fun z => by fun_prop) (fun z => by fun_prop) (fun z α => ?_) (fun z α => ?_) z
  · have := (((hasDerivAt_id z).mul_const (Real.cos α)).sin.const_mul (Real.cos α)).neg
    exact this.congr_deriv (by simp; ring)
  · rw [abs_neg, abs_mul, abs_pow]; exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)) (abs_nonneg _) (Real.abs_cos_le_one _)

/-- Bessel's equation -/
theorem bessel (z : ℝ) : z * J2 z + J1 z + z * J z = 0 := by
  have h : ∫ α in (0:ℝ)..(2 * Real.pi), (Real.cos α * Real.sin (z * Real.cos α) - z * (Real.sin α ^ 2 * Real.cos (z * Real.cos α))) = 0 := by
    have hd : ∀ α, HasDerivAt (fun α => Real.sin α * Real.sin (z * Real.cos α)) (Real.cos α * Real.sin (z * Real.cos α) - z * (Real.sin α ^ 2 * Real.cos (z * Real.cos α))) α := fun α =>
      ((Real.hasDerivAt_sin α).mul (((Real.hasDerivAt_cos α).const_mul z).sin)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun α _ => hd α) ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    simp
  have e : z * J2 z + J1 z + z * J z = -((2 * Real.pi)⁻¹ * ∫ α in (0:ℝ)..(2 * Real.pi), (Real.cos α * Real.sin (z * Real.cos α) - z * (Real.sin α ^ 2 * Real.cos (z * Real.cos α)))) := by
    unfold J J1 J2
    have c1 : IntervalIntegrable (fun α => -(Real.cos α ^ 2 * Real.cos (z * Real.cos α))) volume 0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
    have c2 : IntervalIntegrable (fun α => -(Real.cos α * Real.sin (z * Real.cos α))) volume 0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
    have c3 : IntervalIntegrable (fun α => Real.cos (z * Real.cos α)) volume 0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
    have : ∀ A B C D : ℝ, z * A + B + z * C = -D → z * ((2 * Real.pi)⁻¹ * A) + (2 * Real.pi)⁻¹ * B + z * ((2 * Real.pi)⁻¹ * C) = -((2 * Real.pi)⁻¹ * D) := fun A B C D h => by
      linear_combination (2 * Real.pi)⁻¹ * h
    apply this
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (c1.const_mul z) c2,
      ← intervalIntegral.integral_add ((c1.const_mul z).add c2) (c3.const_mul z), ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun α _ => ?_
    have := Real.sin_sq_add_cos_sq α
    linear_combination -(z * Real.cos (z * Real.cos α)) * this
  rw [e, h]; simp

/-! ### The amplitude equation -/

noncomputable def u (z : ℝ) : ℝ := √z * J z
noncomputable def v (z : ℝ) : ℝ := J z / (2 * √z) + √z * J1 z

theorem hasDerivAt_u {z : ℝ} (hz : 0 < z) : HasDerivAt u (v z) z := by
  have := (Real.hasDerivAt_sqrt hz.ne').mul (hasDerivAt_J z)
  exact this.congr_deriv (by unfold v; ring)

theorem hasDerivAt_v {z : ℝ} (hz : 0 < z) : HasDerivAt v (-u z - u z / (4 * z ^ 2)) z := by
  have s0 : √z ≠ 0 := (Real.sqrt_pos.2 hz).ne'
  have hs : √z ^ 2 = z := Real.sq_sqrt hz.le
  have := ((hasDerivAt_J z).div ((Real.hasDerivAt_sqrt hz.ne').const_mul 2) (by positivity)).add ((Real.hasDerivAt_sqrt hz.ne').mul (hasDerivAt_J1 z))
  refine this.congr_deriv ?_
  have b := bessel z
  have e : J2 z = -(J1 z / z) - J z := by field_simp; linear_combination b
  rw [e]; unfold u
  generalize √z = s at *
  subst hs
  field_simp; ring

/-- `u² + v²` hardly grows -/
theorem energy {z0 z : ℝ} (h0 : 0 < z0) (h : z0 ≤ z) : (u z ^ 2 + v z ^ 2) * Real.exp (1 / (4 * z)) ≤ (u z0 ^ 2 + v z0 ^ 2) * Real.exp (1 / (4 * z0)) := by
  have hd : ∀ t, 0 < t → HasDerivAt (fun t => (u t ^ 2 + v t ^ 2) * Real.exp (1 / (4 * t)))
      ((2 * u t * v t + 2 * v t * (-u t - u t / (4 * t ^ 2))) * Real.exp (1 / (4 * t)) + (u t ^ 2 + v t ^ 2) * (Real.exp (1 / (4 * t)) * (-(1 / (4 * t ^ 2))))) t := fun t ht => by
    have e : HasDerivAt (fun t : ℝ => 1 / (4 * t)) (-(1 / (4 * t ^ 2))) t := by
      have := (hasDerivAt_inv ht.ne').const_mul (1 / 4)
      refine (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
      · simp only [one_div, mul_inv]
      · field_simp
    have := (((hasDerivAt_u ht).pow 2).add ((hasDerivAt_v ht).pow 2)).mul e.exp
    exact this.congr_deriv (by simp)
  have a : AntitoneOn (fun t => (u t ^ 2 + v t ^ 2) * Real.exp (1 / (4 * t))) (Ici z0) := antitoneOn_of_deriv_nonpos (convex_Ici z0)
    (fun t ht => (hd t (h0.trans_le ht)).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (h0.trans_le (interior_subset ht))).differentiableAt.differentiableWithinAt) (fun t ht => by
      have ht : 0 < t := h0.trans_le (interior_subset ht)
      rw [(hd t ht).deriv]
      have : (2 * u t * v t + 2 * v t * (-u t - u t / (4 * t ^ 2))) * Real.exp (1 / (4 * t)) + (u t ^ 2 + v t ^ 2) * (Real.exp (1 / (4 * t)) * (-(1 / (4 * t ^ 2)))) =
          -(Real.exp (1 / (4 * t)) * (1 / (4 * t ^ 2)) * (u t + v t) ^ 2) := by field_simp; ring
      rw [this]; have := Real.exp_pos (1 / (4 * t)); rw [neg_nonpos]; positivity)
  exact a self_mem_Ici h h

theorem u_le {z0 z M : ℝ} (h0 : 0 < z0) (h : z0 ≤ z) (hM : 0 ≤ M) (hE : (u z0 ^ 2 + v z0 ^ 2) * Real.exp (1 / (4 * z0)) ≤ M ^ 2) : |u z| ≤ M := by
  have h1 := (energy h0 h).trans hE
  have hz : 0 < z := h0.trans_le h
  have e : 1 ≤ Real.exp (1 / (4 * z)) := Real.one_le_exp (by positivity)
  refine abs_le_of_sq_le_sq ?_ hM
  nlinarith [sq_nonneg (v z), sq_nonneg (u z), add_nonneg (sq_nonneg (u z)) (sq_nonneg (v z))]

/-- the two slowly varying amplitudes -/
noncomputable def Am (z : ℝ) : ℝ := u z * Real.cos z - v z * Real.sin z
noncomputable def Bm (z : ℝ) : ℝ := u z * Real.sin z + v z * Real.cos z

theorem slow {f f' : ℝ → ℝ} {z0 z M : ℝ} (h0 : 0 < z0) (h : z0 ≤ z) (hM : 0 ≤ M) (hf : ∀ t, z0 ≤ t → HasDerivAt f (f' t) t) (hb : ∀ t, z0 ≤ t → |f' t| ≤ M / (4 * t ^ 2)) : |f z - f z0| ≤ M / (4 * z0) := by
  have hg : ∀ t, 0 < t → HasDerivAt (fun t : ℝ => -(M / 4) * t⁻¹) (M / (4 * t ^ 2)) t := fun t ht => ((hasDerivAt_inv ht.ne').const_mul (-(M / 4))).congr_deriv (by field_simp)
  have mono : ∀ s : ℝ, |s| = 1 → s * (f z - f z0) ≤ M / (4 * z0) := fun s hs => by
    have a : MonotoneOn (fun t => -(M / 4) * t⁻¹ - s * f t) (Ici z0) := monotoneOn_of_deriv_nonneg (convex_Ici z0)
      (fun t ht => ((hg t (h0.trans_le ht)).sub ((hf t ht).const_mul s)).continuousAt.continuousWithinAt)
      (fun t ht => ((hg t (h0.trans_le (interior_subset ht))).sub ((hf t (interior_subset ht)).const_mul s)).differentiableAt.differentiableWithinAt) (fun t ht => by
        have ht := interior_subset ht
        have e : deriv (fun t => -(M / 4) * t⁻¹ - s * f t) t = M / (4 * t ^ 2) - s * f' t := ((hg t (h0.trans_le ht)).sub ((hf t ht).const_mul s)).deriv
        rw [e]
        have : s * f' t ≤ M / (4 * t ^ 2) := (le_abs_self _).trans (by rw [abs_mul, hs, one_mul]; exact hb t ht)
        linarith)
    have := a self_mem_Ici h h
    simp only at this
    have p : 0 ≤ M / 4 * z⁻¹ := by have := h0.trans_le h; positivity
    have q : M / (4 * z0) = M / 4 * z0⁻¹ := by field_simp
    rw [q]; linarith
  rw [abs_le]
  have a := mono 1 (by simp); have b := mono (-1) (by simp)
  constructor <;> linarith

theorem u_asym {z0 z M : ℝ} (h0 : 0 < z0) (h : z0 ≤ z) (hM : 0 ≤ M) (hE : (u z0 ^ 2 + v z0 ^ 2) * Real.exp (1 / (4 * z0)) ≤ M ^ 2) :
    |u z - (Am z0 * Real.cos z + Bm z0 * Real.sin z)| ≤ M / (2 * z0) := by
  have pos : ∀ t, z0 ≤ t → 0 < t := fun t ht => h0.trans_le ht
  have bd : ∀ t s : ℝ, z0 ≤ t → |s| ≤ 1 → |u t * s / (4 * t ^ 2)| ≤ M / (4 * t ^ 2) := fun t s ht hs => by
    have := pos t ht
    rw [abs_div, abs_of_pos (by positivity : 0 < 4 * t ^ 2), abs_mul]
    exact div_le_div_of_nonneg_right (by nlinarith [u_le h0 ht hM hE, abs_nonneg (u t), abs_nonneg s]) (by positivity)
  have hA := slow (f := Am) (f' := fun t => u t * Real.sin t / (4 * t ^ 2)) h0 h hM (fun t ht =>
    (((hasDerivAt_u (pos t ht)).mul (Real.hasDerivAt_cos t)).sub ((hasDerivAt_v (pos t ht)).mul (Real.hasDerivAt_sin t))).congr_deriv (by ring)) (fun t ht => bd t _ ht (Real.abs_sin_le_one _))
  have hB := slow (f := Bm) (f' := fun t => u t * (-Real.cos t) / (4 * t ^ 2)) h0 h hM (fun t ht =>
    (((hasDerivAt_u (pos t ht)).mul (Real.hasDerivAt_sin t)).add ((hasDerivAt_v (pos t ht)).mul (Real.hasDerivAt_cos t))).congr_deriv (by ring)) (fun t ht => bd t _ ht (by rw [abs_neg]; exact Real.abs_cos_le_one _))
  have e : u z - (Am z0 * Real.cos z + Bm z0 * Real.sin z) = (Am z - Am z0) * Real.cos z + (Bm z - Bm z0) * Real.sin z := by
    unfold Am Bm; linear_combination (-(u z)) * Real.sin_sq_add_cos_sq z
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have q : M / (2 * z0) = M / (4 * z0) + M / (4 * z0) := by field_simp; ring
  rw [q]
  refine add_le_add ?_ ?_
  · nlinarith [Real.abs_cos_le_one z, abs_nonneg (Real.cos z), abs_nonneg (Am z - Am z0)]
  · nlinarith [Real.abs_sin_le_one z, abs_nonneg (Real.sin z), abs_nonneg (Bm z - Bm z0)]

/-! ### Power series -/

/-- the mean of `cos ^ (2 n)` -/
noncomputable def cm (n : ℕ) : ℝ := ∏ i ∈ range n, (2 * i + 1 : ℝ) / (2 * i + 2)

theorem mean_cos_pow (n : ℕ) : (2 * Real.pi)⁻¹ * ∫ α in (0:ℝ)..(2 * Real.pi), Real.cos α ^ (2 * n) = cm n := by
  induction n with
  | zero => simp [cm]; field_simp
  | succ n ih =>
    have h := integral_cos_pow (a := 0) (b := 2 * Real.pi) (2 * n)
    have : 2 * (n + 1) = 2 * n + 2 := by ring
    rw [this, h]
    simp only [Real.sin_two_pi, Real.sin_zero, mul_zero, sub_zero, zero_div, zero_add]
    unfold cm; rw [prod_range_succ]; unfold cm at ih; rw [← ih]; push_cast; ring

theorem J_series (N : ℕ) {z : ℝ} (hz : 0 ≤ z) : |J z - ∑ n ∈ range N, (-1) ^ n * (z ^ (2 * n) / (2 * n).factorial) * cm n| ≤ z ^ (2 * N) / (2 * N).factorial := by
  have pi := Real.pi_pos
  have e : ∑ n ∈ range N, (-1) ^ n * (z ^ (2 * n) / (2 * n).factorial) * cm n = (2 * Real.pi)⁻¹ * ∫ α in (0:ℝ)..(2 * Real.pi), cosT N (z * Real.cos α) := by
    unfold cosT
    rw [intervalIntegral.integral_finsetSum (fun n _ => (by fun_prop : Continuous _).intervalIntegrable _ _), mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [← mean_cos_pow n, mul_left_comm, ← intervalIntegral.integral_const_mul]
    congr 1; refine intervalIntegral.integral_congr fun α _ => ?_
    simp only [mul_pow]; ring
  have c : Continuous fun α => cosT N (z * Real.cos α) := by unfold cosT; fun_prop
  rw [e]; unfold J
  rw [← mul_sub, ← intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _) (c.intervalIntegrable _ _), abs_mul, abs_of_pos (by positivity)]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi) (C := z ^ (2 * N) / (2 * N).factorial) (f := fun α => Real.cos (z * Real.cos α) - cosT N (z * Real.cos α)) (fun α _ => by
    refine (cos_taylor N _).trans ?_
    gcongr
    rw [abs_mul, abs_of_nonneg hz]; exact mul_le_of_le_one_right hz (Real.abs_cos_le_one _))
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at this
  calc _ ≤ (2 * Real.pi)⁻¹ * (z ^ (2 * N) / (2 * N).factorial * (2 * Real.pi)) := by gcongr
    _ = _ := by field_simp

theorem J1_series (N : ℕ) {z : ℝ} (hz : 0 ≤ z) : |J1 z + ∑ n ∈ range N, (-1) ^ n * (z ^ (2 * n + 1) / (2 * n + 1).factorial) * cm (n + 1)| ≤ z ^ (2 * N + 1) / (2 * N + 1).factorial := by
  have pi := Real.pi_pos
  have e : ∑ n ∈ range N, (-1) ^ n * (z ^ (2 * n + 1) / (2 * n + 1).factorial) * cm (n + 1) = (2 * Real.pi)⁻¹ * ∫ α in (0:ℝ)..(2 * Real.pi), Real.cos α * sinT N (z * Real.cos α) := by
    unfold sinT
    simp only [mul_sum]
    rw [intervalIntegral.integral_finsetSum (fun n _ => (by fun_prop : Continuous _).intervalIntegrable _ _), mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [← mean_cos_pow (n + 1), mul_left_comm, ← intervalIntegral.integral_const_mul]
    congr 1; refine intervalIntegral.integral_congr fun α _ => ?_
    simp only [mul_pow]; ring
  have c : Continuous fun α => Real.cos α * sinT N (z * Real.cos α) := by unfold sinT; fun_prop
  rw [e]; unfold J1
  rw [← mul_add, ← intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _) (c.intervalIntegrable _ _), abs_mul, abs_of_pos (by positivity)]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi) (C := z ^ (2 * N + 1) / (2 * N + 1).factorial)
    (f := fun α => -(Real.cos α * Real.sin (z * Real.cos α)) + Real.cos α * sinT N (z * Real.cos α)) (fun α _ => by
    rw [show -(Real.cos α * Real.sin (z * Real.cos α)) + Real.cos α * sinT N (z * Real.cos α) = -(Real.cos α * (Real.sin (z * Real.cos α) - sinT N (z * Real.cos α))) by ring, norm_neg, Real.norm_eq_abs, abs_mul]
    have h1 := sin_taylor N (z * Real.cos α)
    have h2 : |z * Real.cos α| ^ (2 * N + 1) / (2 * N + 1).factorial ≤ z ^ (2 * N + 1) / (2 * N + 1).factorial := by
      gcongr
      rw [abs_mul, abs_of_nonneg hz]; exact mul_le_of_le_one_right hz (Real.abs_cos_le_one _)
    nlinarith [Real.abs_cos_le_one α, abs_nonneg (Real.cos α), abs_nonneg (Real.sin (z * Real.cos α) - sinT N (z * Real.cos α))])
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at this
  calc _ ≤ (2 * Real.pi)⁻¹ * (z ^ (2 * N + 1) / (2 * N + 1).factorial * (2 * Real.pi)) := by gcongr
    _ = _ := by field_simp
end SigmaFourteen.Rotlat
