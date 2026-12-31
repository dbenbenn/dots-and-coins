import Solutions.Sigma15.Rule
import Solutions.Sigma15.Sector
/-!
# Boxes: the area measure in the coordinates of a box, the density, and the rule of a regular box

`U` is the uniform probability on `[-1, 1]²`; `x` is the coordinate of the direction, `y` that of the level.
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Rule
open MeasureTheory Finset Tile Ends Arcs SigmaFourteen

/-- uniform probability on `[-1, 1]` -/
def u1 : Measure ℝ := ProbabilityTheory.cond volume (Set.Icc (-1) 1)
/-- uniform probability on the box -/
def U : Measure (ℝ × ℝ) := u1.prod u1

instance : IsProbabilityMeasure u1 := ProbabilityTheory.cond_isProbabilityMeasure_of_finite (by simp) (by simp)
instance : IsProbabilityMeasure U := by unfold U; infer_instance

theorem integral_u1 (f : ℝ → ℝ) : ∫ x, f x ∂u1 = (∫ x in (-1 : ℝ)..1, f x) / 2 := by
  rw [u1, ProbabilityTheory.cond, integral_smul_measure, intervalIntegral.integral_of_le (by norm_num), integral_Icc_eq_integral_Ioc, Real.volume_Icc]
  norm_num; ring

theorem ae_u1 : ∀ᵐ x ∂u1, |x| ≤ 1 := (ProbabilityTheory.ae_cond_mem measurableSet_Icc).mono fun x hx => abs_le.2 hx

theorem ae_U : ∀ᵐ z ∂U, |z.1| ≤ 1 ∧ |z.2| ≤ 1 := by
  have h1 : ∀ᵐ z ∂U, |z.1| ≤ 1 := Measure.quasiMeasurePreserving_fst.ae ae_u1
  have h2 : ∀ᵐ z ∂U, |z.2| ≤ 1 := Measure.quasiMeasurePreserving_snd.ae ae_u1
  exact h1.and h2

theorem intU {F : ℝ × ℝ → ℝ} (hF : Measurable F) {C : ℝ} (h : ∀ z : ℝ × ℝ, |z.1| ≤ 1 → |z.2| ≤ 1 → |F z| ≤ C) : Integrable F U :=
  Integrable.of_bound hF.aestronglyMeasurable C (ae_U.mono fun z hz => h z hz.1 hz.2)

theorem absU {F : ℝ × ℝ → ℝ} {C : ℝ} (h : ∀ z : ℝ × ℝ, |z.1| ≤ 1 → |z.2| ≤ 1 → |F z| ≤ C) : |∫ z, F z ∂U| ≤ C := by
  simpa using norm_integral_le_of_norm_le_const (μ := U) (f := F) (C := C) (ae_U.mono fun z hz => h z hz.1 hz.2)

theorem integral_U {F : ℝ × ℝ → ℝ} (hF : Integrable F U) : ∫ z, F z ∂U = (∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1, F (x, y)) / 4 := by
  rw [U, integral_prod _ hF, integral_u1]
  simp only [integral_u1]
  rw [intervalIntegral.integral_div]; ring

theorem u1_neg : MeasurePreserving (fun x : ℝ => -x) u1 u1 := by
  refine ⟨measurable_neg, ?_⟩
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage (s := Set.Icc (-1 : ℝ) 1) measurableSet_Icc
  have e : (fun x : ℝ => -x) ⁻¹' Set.Icc (-1) 1 = Set.Icc (-1) 1 := by ext x; simp [neg_le, and_comm]
  rw [u1, ProbabilityTheory.cond, Measure.map_smul]
  congr 1
  have := h.map_eq
  change Measure.map (fun x : ℝ => -x) _ = _ at this
  rwa [show (Neg.neg ⁻¹' Set.Icc (-1 : ℝ) 1) = Set.Icc (-1) 1 from e] at this

theorem U_flip (F : ℝ × ℝ → ℝ) (hF : Measurable F) : ∫ z, F (-z.1, z.2) ∂U = ∫ z, F z ∂U :=
  (u1_neg.prod (MeasurePreserving.id u1)).integral_comp' (f := (MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl ℝ)) F

theorem U_x : ∫ z, z.1 ∂U = 0 := by
  have := U_flip (fun z => z.1) measurable_fst
  simp only [integral_neg] at this; linarith

theorem U_xx : ∫ z, z.1 ^ 2 ∂U = 1 / 3 := by
  rw [integral_U (intU (C := 1) (by fun_prop) fun z h _ => by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h)]
  simp [integral_pow]; norm_num

/-! ### Closed forms -/

theorem U_lin {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ u, |u| ≤ C → |f u| ≤ C) (m p q : ℝ) (hm : |m| + |p| + |q| ≤ C) :
    ∫ z, f (m + p * z.1 + q * z.2) ∂U = (∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1, f (m + p * x + q * y)) / 4 :=
  integral_U (intU (C := C) (hf.comp (by fun_prop)) fun z h1 h2 => hC _ (by
    refine le_trans ?_ hm
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) ?_)
    · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h1
    · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h2))

/-- `tri`: the tail of a linear end. -/
theorem U_tri {m p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) :
    ∫ z, pp (m + p * z.1 + q * z.2) ∂U =
      (c3 (m + p + q) - c3 (m + p - q) - c3 (m - p + q) + c3 (m - p - q)) / (24 * p * q) := by
  rw [U_lin continuous_pp.measurable (C := |m| + |p| + |q|) (fun u h => by
    rw [abs_of_nonneg (pp_nonneg _)]; exact (max_le (le_abs_self u) (abs_nonneg u)).trans h) m p q le_rfl]
  simp only [integral_pp hq]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub]
  · have e1 : ∀ x : ℝ, m + p * x + q * 1 = (m + q) + p * x := fun x => by ring
    have e2 : ∀ x : ℝ, m + p * x + q * (-1) = (m - q) + p * x := fun x => by ring
    simp only [e1, e2]
    rw [integral_pp_pow 1 hp, integral_pp_pow 1 hp]
    simp only [c3]; push_cast; field_simp; ring_nf
  all_goals exact (Continuous.pow (continuous_pp.comp (by fun_prop)) _).intervalIntegrable _ _

theorem integral_st1 (a b : ℝ) : ∫ u in a..b, st1 u = pp b - pp a := by
  have hi : ∀ a b : ℝ, IntervalIntegrable st1 volume a b := fun a b =>
    (intervalIntegrable_const (c := (1 : ℝ))).mono_fun measurable_st1.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => by beta_reduce; rw [Real.norm_of_nonneg (st1_mem u).1]; simpa using (st1_mem u).2)
  have h : ∀ b : ℝ, ∫ u in (0 : ℝ)..b, st1 u = pp b := by
    intro b
    rcases le_total 0 b with hb | hb
    · rw [intervalIntegral.integral_congr_ae (g := fun _ => (1 : ℝ)) (Filter.Eventually.of_forall fun u hu => ?_), pp_of_nonneg hb]
      · simp
      · rw [Set.uIoc_of_le hb] at hu; exact if_pos hu.1
    · rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ)) (Filter.Eventually.of_forall fun u hu => ?_), pp_of_nonpos hb]
      · simp
      · rw [Set.uIoc_of_ge hb] at hu; exact if_neg (not_lt.2 hu.2)
  rw [← h a, ← h b, intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _)]

/-- `Phi`: the mass that has passed. -/
theorem U_Phi {m p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) :
    Phi1 U (fun z => m + p * z.1 + q * z.2) =
      (pp (m + p + q) ^ 2 - pp (m + p - q) ^ 2 - pp (m - p + q) ^ 2 + pp (m - p - q) ^ 2) / (8 * p * q) := by
  have st : ∀ c : ℝ, ∫ y in (-1 : ℝ)..1, st1 (c + q * y) = (pp (c + q) - pp (c - q)) / q := by
    intro c
    rw [intervalIntegral.integral_comp_add_mul (fun u => st1 u) hq c, integral_st1]
    simp only [smul_eq_mul, mul_one, mul_neg, ← sub_eq_add_neg]; ring
  unfold Phi1
  rw [integral_U (F := fun z => st1 (m + p * z.1 + q * z.2)) (intU (C := 1) (measurable_st1.comp (by fun_prop)) fun z _ _ => by rw [abs_of_nonneg (st1_mem _).1]; exact (st1_mem _).2)]
  simp only [st]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub]
  · have e1 : ∀ x : ℝ, m + p * x + q = (m + q) + p * x := fun x => by ring
    have e2 : ∀ x : ℝ, m + p * x - q = (m - q) + p * x := fun x => by ring
    simp only [e1, e2]
    rw [integral_pp hp, integral_pp hp]
    field_simp; ring_nf
  all_goals exact (continuous_pp.comp (by fun_prop)).intervalIntegrable _ _

/-! ### The density -/

/-- monotone and 1-Lipschitz: the positive part, its complement, and `H` -/
def ML (F : ℝ → ℝ) : Prop := Monotone F ∧ ∀ u v, |F u - F v| ≤ |u - v|

theorem ML.continuous {F : ℝ → ℝ} (h : ML F) : Continuous F :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun u v => by simpa [Real.dist_eq] using h.2 u v).continuous

theorem ml_pp (x : ℝ) : ML fun u => pp (u - x) :=
  ⟨fun u v h => pp_mono (by linarith), fun u v => by simpa [pp] using abs_max_sub_max_le_abs (u - x) (v - x) 0⟩
theorem ml_H (x : ℝ) : ML fun u => H (u - x) := ⟨fun u v h => H_mono (by linarith), fun u v => by simpa using H_lip (u - x) (v - x)⟩
theorem ml_pp' (x : ℝ) : ML fun u => u - pp (u - x) := by
  have e : ∀ u, u - pp (u - x) = min u x := fun u => by
    unfold pp; rcases max_cases (u - x) 0 with h | h <;> rcases min_cases u x with h' | h' <;> linarith
  simp only [e]
  refine ⟨fun u v h => min_le_min h le_rfl, fun u v => ?_⟩
  simpa using abs_min_sub_min_le_max u x v x

theorem abs_mul_le_of {a b c : ℝ} (hb : |b| ≤ 1) (ha : |a| ≤ c) : |a * b| ≤ c := by
  rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans ha

theorem ML.intU {F : ℝ → ℝ} (h : ML F) (m p q : ℝ) {g : ℝ × ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ z : ℝ × ℝ, |z.1| ≤ 1 → |z.2| ≤ 1 → |g z| ≤ C) :
    Integrable (fun z => g z * F (m + p * z.1 + q * z.2)) U := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 (by simp) (by simp))
  refine Rule.intU (C := C * (|F m| + (|p| + |q|))) (hg.mul (h.continuous.measurable.comp (by fun_prop))) fun z h1 h2 => ?_
  rw [abs_mul]
  refine mul_le_mul (hC z h1 h2) ?_ (abs_nonneg _) hC0
  have e : F (m + p * z.1 + q * z.2) = F m + (F (m + p * z.1 + q * z.2) - F m) := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ((h.2 _ _).trans ?_))
  rw [show m + p * z.1 + q * z.2 - m = p * z.1 + q * z.2 by ring]
  exact (abs_add_le _ _).trans (add_le_add (abs_mul_le_of h1 le_rfl) (abs_mul_le_of h2 le_rfl))

/-- First moment of a monotone function: between `0` and that of a linear end. -/
theorem odd_mean {F : ℝ → ℝ} (h : ML F) (m p q : ℝ) :
    ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∫ z, z.1 * F (m + p * z.1 + q * z.2) ∂U = θ * (p / 3) := by
  set G : ℝ × ℝ → ℝ := fun z => z.1 * F (m + p * z.1 + q * z.2) with hG
  have iG : Integrable G U := h.intU m p q measurable_fst (C := 1) fun z h _ => h
  have hGm : Measurable G := measurable_fst.mul (h.continuous.measurable.comp (by fun_prop))
  have iG' : Integrable (fun z => G (-z.1, z.2)) U := by
    have := h.intU m (-p) q (g := fun z => -z.1) measurable_fst.neg (C := 1) fun z h _ => by rwa [abs_neg]
    refine this.congr (Filter.Eventually.of_forall fun z => ?_)
    simp only [hG]; ring_nf
  have e : ∫ z, G z ∂U = ∫ z, (G z + G (-z.1, z.2)) / 2 ∂U := by
    rw [integral_div, integral_add iG iG', U_flip G hGm]; ring
  have pt : ∀ z : ℝ × ℝ, ∃ θ ∈ Set.Icc (0 : ℝ) 1, (G z + G (-z.1, z.2)) / 2 = θ * (p * z.1 ^ 2) := by
    intro z
    obtain ⟨c, hc⟩ : ∃ c, c = m + q * z.2 := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t, t = p * z.1 := ⟨_, rfl⟩
    have e1 : (G z + G (-z.1, z.2)) / 2 = z.1 * (F (c + t) - F (c - t)) / 2 := by
      simp only [hG]; rw [hc, ht]; ring_nf
    -- the difference is a part of 2 t
    have : ∃ θ ∈ Set.Icc (0 : ℝ) 1, F (c + t) - F (c - t) = θ * (2 * t) := by
      have h2 := h.2 (c + t) (c - t)
      rw [show c + t - (c - t) = 2 * t by ring] at h2
      rcases lt_trichotomy t 0 with h0 | h0 | h0
      · have h1 := h.1 (show c + t ≤ c - t by linarith)
        rw [abs_of_nonpos (by linarith), abs_of_neg (by linarith)] at h2
        exact ⟨(F (c + t) - F (c - t)) / (2 * t), ⟨div_nonneg_of_nonpos (by linarith) (by linarith), by rw [div_le_one_of_neg (by linarith)]; linarith⟩,
          by rw [div_mul_cancel₀ _ (by linarith)]⟩
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [h0]⟩
      · have h1 := h.1 (show c - t ≤ c + t by linarith)
        rw [abs_of_nonneg (by linarith), abs_of_pos (by linarith)] at h2
        exact ⟨(F (c + t) - F (c - t)) / (2 * t), ⟨div_nonneg (by linarith) (by linarith), by rw [div_le_one (by linarith)]; linarith⟩,
          by rw [div_mul_cancel₀ _ (by linarith)]⟩
    obtain ⟨θ, hθ, h3⟩ := this
    exact ⟨θ, hθ, by rw [e1, h3, ht]; ring⟩
  have ix : Integrable (fun z : ℝ × ℝ => p * z.1 ^ 2) U := Rule.intU (C := |p|) (by fun_prop) fun z h1 _ =>
    abs_mul_le_of (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) h1) le_rfl
  have ex : ∫ z : ℝ × ℝ, p * z.1 ^ 2 ∂U = p / 3 := by rw [integral_const_mul, U_xx]; ring
  have iS : Integrable (fun z => (G z + G (-z.1, z.2)) / 2) U := (iG.add iG').div_const 2
  rw [e]
  rcases lt_trichotomy p 0 with h0 | h0 | h0
  · have b1 : ∫ z, (G z + G (-z.1, z.2)) / 2 ∂U ≤ 0 := integral_nonpos fun z => by
      obtain ⟨θ, hθ, h1⟩ := pt z; rw [h1]; exact mul_nonpos_of_nonneg_of_nonpos hθ.1 (mul_nonpos_of_nonpos_of_nonneg h0.le (sq_nonneg _))
    have b2 : p / 3 ≤ ∫ z, (G z + G (-z.1, z.2)) / 2 ∂U := by
      rw [← ex]; exact integral_mono ix iS fun z => by
        obtain ⟨θ, hθ, h1⟩ := pt z; beta_reduce; rw [h1]; nlinarith [hθ.1, hθ.2, mul_nonneg (sub_nonneg.2 hθ.2) (mul_nonneg (neg_nonneg.2 h0.le) (sq_nonneg z.1))]
    exact ⟨(∫ z, (G z + G (-z.1, z.2)) / 2 ∂U) / (p / 3), ⟨div_nonneg_of_nonpos b1 (by linarith), by rw [div_le_one_of_neg (by linarith)]; exact b2⟩,
      by rw [div_mul_cancel₀ _ (by linarith)]⟩
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [zero_mul]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun z => ?_)
    obtain ⟨θ, hθ, h1⟩ := pt z; beta_reduce; rw [h1, h0]; simp
  · have b1 : 0 ≤ ∫ z, (G z + G (-z.1, z.2)) / 2 ∂U := integral_nonneg fun z => by
      obtain ⟨θ, hθ, h1⟩ := pt z; beta_reduce; rw [h1]; exact mul_nonneg hθ.1 (mul_nonneg h0.le (sq_nonneg _))
    have b2 : ∫ z, (G z + G (-z.1, z.2)) / 2 ∂U ≤ p / 3 := by
      rw [← ex]; exact integral_mono iS ix fun z => by
        obtain ⟨θ, hθ, h1⟩ := pt z; beta_reduce; rw [h1]; nlinarith [hθ.1, hθ.2, mul_nonneg (sub_nonneg.2 hθ.2) (mul_nonneg h0.le (sq_nonneg z.1))]
    exact ⟨(∫ z, (G z + G (-z.1, z.2)) / 2 ∂U) / (p / 3), ⟨div_nonneg b1 (by linarith), by rw [div_le_one (by linarith)]; exact b2⟩,
      by rw [div_mul_cancel₀ _ (by linarith)]⟩

/-- The density of a box: `1 + k x` up to `et`, total mass `1`. -/
structure Dens (w : ℝ → ℝ) (k et : ℝ) : Prop where
  meas : Measurable w
  nonneg : ∀ x, 0 ≤ w x
  near : ∀ x, |x| ≤ 1 → |w x - (1 + k * x)| ≤ et
  mass : ∫ z, w z.1 ∂U = 1

/-- the box with its density -/
def lam (w : ℝ → ℝ) : Measure (ℝ × ℝ) := U.withDensity fun z => ENNReal.ofReal (w z.1)

variable {w : ℝ → ℝ} {k et : ℝ}

theorem Dens.bd (h : Dens w k et) {x : ℝ} (hx : |x| ≤ 1) : |w x| ≤ 1 + |k| + et := by
  have h1 := h.near x hx
  have h2 := abs_mul_le_of (a := k) hx le_rfl
  have := abs_le.1 h1; have := abs_le.1 h2
  rw [abs_of_nonneg (h.nonneg x)]; linarith

theorem Dens.integral (h : Dens w k et) (F : ℝ × ℝ → ℝ) : ∫ z, F z ∂lam w = ∫ z, w z.1 * F z ∂U := by
  rw [lam, integral_withDensity_eq_integral_toReal_smul (f := fun z : ℝ × ℝ => ENNReal.ofReal (w z.1)) (h.meas.comp measurable_fst).ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h.nonneg _), smul_eq_mul]

theorem Dens.isProb (h : Dens w k et) : IsProbabilityMeasure (lam w) := by
  have hi : Integrable (fun z : ℝ × ℝ => w z.1) U := Rule.intU (h.meas.comp measurable_fst) fun z h1 _ => h.bd h1
  refine ⟨?_⟩
  rw [lam, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun z => h.nonneg _), h.mass, ENNReal.ofReal_one]

theorem ae_lam (w : ℝ → ℝ) : ∀ᵐ z ∂lam w, |z.1| ≤ 1 ∧ |z.2| ≤ 1 := (withDensity_absolutelyContinuous _ _).ae_le ae_U

/-- **Point 3, density**: for the positive part, its complement and `H`, replacing the density by the shift `k p / 3` costs `|k p| / 3 + et (|p| + |q|)`. -/
theorem law_lip (h : Dens w k et) {F : ℝ → ℝ} (hF : ML F) (m p q : ℝ) :
    |∫ z, F (m + p * z.1 + q * z.2) ∂lam w - ∫ z, F (m + k * p / 3 + p * z.1 + q * z.2) ∂U| ≤ |k * p| / 3 + et * (|p| + |q|) := by
  have het : 0 ≤ et := (abs_nonneg _).trans (h.near 0 (by simp))
  obtain ⟨L, hL⟩ : ∃ L : ℝ × ℝ → ℝ, L = fun z => m + p * z.1 + q * z.2 := ⟨_, rfl⟩
  have i1 : Integrable (fun z => F (L z)) U := by simpa [hL] using hF.intU m p q (g := fun _ => 1) measurable_const (C := 1) (by simp)
  have i2 : Integrable (fun z => z.1 * F (L z)) U := by rw [hL]; exact hF.intU m p q measurable_fst (C := 1) fun z h _ => h
  have εm : Measurable fun z : ℝ × ℝ => w z.1 - (1 + k * z.1) := (h.meas.comp measurable_fst).sub (by fun_prop)
  have i3 : Integrable (fun z => (w z.1 - (1 + k * z.1)) * F (L z)) U := by rw [hL]; exact hF.intU m p q εm (C := et) fun z h1 _ => h.near _ h1
  have i4 : Integrable (fun z : ℝ × ℝ => w z.1 - (1 + k * z.1)) U := Rule.intU εm fun z h1 _ => h.near _ h1
  have ix : Integrable (fun z : ℝ × ℝ => z.1) U := Rule.intU (C := 1) measurable_fst fun z h _ => h
  have iw : Integrable (fun z : ℝ × ℝ => w z.1) U := Rule.intU (h.meas.comp measurable_fst) fun z h1 _ => h.bd h1
  have i5 : Integrable (fun z => F (L z + k * p / 3)) U := by
    have := hF.intU (m + k * p / 3) p q (g := fun _ => 1) measurable_const (C := 1) (by simp)
    refine this.congr (Filter.Eventually.of_forall fun z => ?_)
    simp only [hL, one_mul]; congr 1; ring
  have e0 : ∫ z : ℝ × ℝ, (w z.1 - (1 + k * z.1)) ∂U = 0 := by
    rw [isub (fun z : ℝ × ℝ => w z.1) (fun z => 1 + k * z.1) iw ((integrable_const _).add (ix.const_mul k)), h.mass,
      integral_add (integrable_const _) (ix.const_mul k), integral_const_mul, U_x]; simp
  have e1 : ∫ z, w z.1 * F (L z) ∂U = ∫ z, F (L z) ∂U + k * ∫ z, z.1 * F (L z) ∂U + ∫ z, (w z.1 - (1 + k * z.1)) * (F (L z) - F m) ∂U := by
    have e2 : ∫ z, (w z.1 - (1 + k * z.1)) * (F (L z) - F m) ∂U = ∫ z, (w z.1 - (1 + k * z.1)) * F (L z) ∂U := by
      simp only [mul_sub]
      rw [isub (fun z => (w z.1 - (1 + k * z.1)) * F (L z)) _ i3 (i4.mul_const _), integral_mul_const, e0]; simp
    rw [e2, ← integral_const_mul, ← integral_add i1 (i2.const_mul k), ← integral_add (f := fun z => F (L z) + k * (z.1 * F (L z))) (i1.add (i2.const_mul k)) i3]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => by beta_reduce; ring)
  have b3 : |∫ z, (w z.1 - (1 + k * z.1)) * (F (L z) - F m) ∂U| ≤ et * (|p| + |q|) := absU fun z h1 h2 => by
    rw [abs_mul]
    refine mul_le_mul (h.near _ h1) ((hF.2 _ _).trans ?_) (abs_nonneg _) het
    rw [hL]; beta_reduce
    rw [show m + p * z.1 + q * z.2 - m = p * z.1 + q * z.2 by ring]
    exact (abs_add_le _ _).trans (add_le_add (abs_mul_le_of h1 le_rfl) (abs_mul_le_of h2 le_rfl))
  obtain ⟨θ, hθ, e4⟩ := odd_mean hF m p q
  -- the shift
  have sh : ∃ η ∈ Set.Icc (0 : ℝ) 1, ∫ z, F (L z + k * p / 3) ∂U - ∫ z, F (L z) ∂U = η * (k * p / 3) := by
    rw [← isub (fun z => F (L z + k * p / 3)) _ i5 i1]
    obtain ⟨t, ht⟩ : ∃ t, t = k * p / 3 := ⟨_, rfl⟩
    simp only [← ht] at i5 ⊢
    have a := absU (F := fun z => F (L z + t) - F (L z)) (C := |t|) fun z _ _ => by simpa using hF.2 (L z + t) (L z)
    rcases lt_trichotomy t 0 with h0 | h0 | h0
    · have s : ∫ z, (F (L z + t) - F (L z)) ∂U ≤ 0 := integral_nonpos fun z => sub_nonpos.2 (hF.1 (by linarith))
      rw [abs_of_nonpos s, abs_of_neg h0] at a
      exact ⟨_ / t, ⟨div_nonneg_of_nonpos s h0.le, by rw [div_le_one_of_neg h0]; linarith⟩, (div_mul_cancel₀ _ h0.ne).symm⟩
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [h0]⟩
    · have s : 0 ≤ ∫ z, (F (L z + t) - F (L z)) ∂U := integral_nonneg fun z => sub_nonneg.2 (hF.1 (by linarith))
      rw [abs_of_nonneg s, abs_of_pos h0] at a
      exact ⟨_ / t, ⟨div_nonneg s h0.le, by rw [div_le_one h0]; linarith⟩, (div_mul_cancel₀ _ h0.ne').symm⟩
  obtain ⟨η, hη, e5⟩ := sh
  have e6 : ∀ z : ℝ × ℝ, m + k * p / 3 + p * z.1 + q * z.2 = L z + k * p / 3 := fun z => by rw [hL]; ring
  have e7 : ∀ z : ℝ × ℝ, m + p * z.1 + q * z.2 = L z := fun z => by rw [hL]
  simp only [e6, e7] at e4 ⊢
  rw [h.integral, e1, e4]
  have b1 : |(θ - η) * (k * p / 3)| ≤ |k * p| / 3 := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    exact mul_le_of_le_one_left (by positivity) (abs_le.2 ⟨by linarith [hθ.1, hη.2], by linarith [hθ.2, hη.1]⟩)
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add b1 b3))
  congr 1
  linear_combination -e5

end SigmaFifteen.Rule
