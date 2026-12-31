import Solutions.Sigma15.Model
/-!
# The density of a box, the areas of boxes, and rational weights

The width of a band in the direction `u` is `max lo (min hi (cos u)⁻²) - lo`. A linear model of `(cos u)⁻² - lo` with one remainder gives the slope `k`, the remainder `et`
and the mean `W` of the density (`check/crit3.py`). The cut directions need not be boundaries of boxes: `ω` takes care of a kink.
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Model
open MeasureTheory Finset Tile Ends Arcs SigmaFourteen Rule

theorem integral_affine_U (a b : ℝ) : ∫ z, (a + b * z.1) ∂U = a := by
  have i1 : Integrable (fun z : ℝ × ℝ => b * z.1) U := (intU (C := 1) measurable_fst fun z h _ => h).const_mul b
  rw [integral_add (integrable_const a) i1, integral_const_mul, U_x]; simp

/-- the clamped width near a linear function that is itself almost in the allowed range -/
theorem wid_near {lo hi u L ω : ℝ} (hlh : lo ≤ hi) (h : |(Real.cos u ^ 2)⁻¹ - lo - L| ≤ ω) (h0 : -ω ≤ L) (h1 : L ≤ hi - lo + ω) : |wid lo hi u - L| ≤ ω := by
  have a := abs_le.1 h
  unfold wid
  rw [abs_le]
  rcases min_cases hi (Real.cos u ^ 2)⁻¹ with m | m <;> rcases max_cases lo (min hi (Real.cos u ^ 2)⁻¹) with n | n <;> rw [n.1] <;> constructor <;>
    first | linarith | (rw [m.1]; linarith) | (rw [m.1] at n; linarith)

/-- **`k`, `et` and the mean of the density** from a linear model `w₀ + w₁ x` of `(cos u)⁻² - lo`. -/
theorem dens_model {lo hi c a w₀ w₁ ω k et : ℝ} (hlh : lo ≤ hi) (h : ∀ x : ℝ, |x| ≤ 1 → |(Real.cos (c + a * x) ^ 2)⁻¹ - lo - (w₀ + w₁ * x)| ≤ ω)
    (h0 : |w₁| ≤ w₀ + ω) (h1 : w₀ + |w₁| ≤ hi - lo + ω) (hω : ω < w₀) (het : 0 ≤ et) (he : (2 + |k|) * ω + |w₁ - k * w₀| ≤ et * (w₀ - ω)) :
    |∫ z, wid lo hi (c + a * z.1) ∂U - w₀| ≤ ω ∧ 0 < ∫ z, wid lo hi (c + a * z.1) ∂U ∧
      ∀ x, |x| ≤ 1 → |wid lo hi (c + a * x) / (∫ z, wid lo hi (c + a * z.1) ∂U) - (1 + k * x)| ≤ et := by
  have near : ∀ x : ℝ, |x| ≤ 1 → |wid lo hi (c + a * x) - (w₀ + w₁ * x)| ≤ ω := fun x hx => by
    have b := abs_le.1 (mul_box (c := w₁) hx)
    exact wid_near hlh (h x hx) (by linarith) (by linarith)
  have m1 : Measurable fun z : ℝ × ℝ => wid lo hi (c + a * z.1) := (measurable_wid lo hi).comp ((measurable_fst.const_mul a).const_add c)
  have i1 : Integrable (fun z : ℝ × ℝ => wid lo hi (c + a * z.1)) U := intU (C := hi - lo) m1 fun z _ _ => by
    rw [abs_of_nonneg (wid_nonneg _ _ _)]; exact wid_le hlh _
  have i2 : Integrable (fun z : ℝ × ℝ => w₀ + w₁ * z.1) U := (integrable_const w₀).add ((intU (C := 1) measurable_fst fun z h _ => h).const_mul w₁)
  obtain ⟨W, hW⟩ : ∃ W, W = ∫ z, wid lo hi (c + a * z.1) ∂U := ⟨_, rfl⟩
  have e1 : |W - w₀| ≤ ω := by
    have := absU (F := fun z => wid lo hi (c + a * z.1) - (w₀ + w₁ * z.1)) fun z hz _ => near z.1 hz
    rwa [isub (fun z : ℝ × ℝ => wid lo hi (c + a * z.1)) _ i1 i2, integral_affine_U, ← hW] at this
  have e2 := abs_le.1 e1
  have W0 : 0 < W := by linarith
  rw [← hW]
  refine ⟨e1, W0, fun x hx => ?_⟩
  have e3 : wid lo hi (c + a * x) / W - (1 + k * x) = ((wid lo hi (c + a * x) - (w₀ + w₁ * x)) + (w₀ - W) + ((w₁ - k * w₀) * x + k * ((w₀ - W) * x))) / W := by
    field_simp; ring
  rw [e3, abs_div, abs_of_pos W0, div_le_iff₀ W0]
  have b1 := near x hx
  have b2 : |w₀ - W| ≤ ω := by rwa [abs_sub_comm]
  have b3 := mul_box (c := w₁ - k * w₀) hx
  have b4 : |k * ((w₀ - W) * x)| ≤ |k| * ω := mul_leB le_rfl ((mul_box hx).trans b2)
  have b5 : et * (w₀ - ω) ≤ et * W := mul_le_mul_of_nonneg_left (by linarith) het
  have b6 := abs3 (wid lo hi (c + a * x) - (w₀ + w₁ * x)) (w₀ - W) ((w₁ - k * w₀) * x + k * ((w₀ - W) * x))
  have b7 := abs_add_le ((w₁ - k * w₀) * x) (k * ((w₀ - W) * x))
  linarith

/-- A box below the hexagon: constant density. -/
theorem dens_full {lo hi c a : ℝ} (hlh : lo < hi) (h : ∀ x : ℝ, |x| ≤ 1 → hi ≤ (Real.cos (c + a * x) ^ 2)⁻¹) :
    ∫ z, wid lo hi (c + a * z.1) ∂U = hi - lo ∧ 0 < ∫ z, wid lo hi (c + a * z.1) ∂U ∧
      ∀ x, |x| ≤ 1 → |wid lo hi (c + a * x) / (∫ z, wid lo hi (c + a * z.1) ∂U) - (1 + 0 * x)| ≤ 0 := by
  have w : ∀ x : ℝ, |x| ≤ 1 → wid lo hi (c + a * x) = hi - lo := fun x hx => by rw [wid, min_eq_left (h x hx), max_eq_right hlh.le]
  have e : ∫ z, wid lo hi (c + a * z.1) ∂U = hi - lo := by
    rw [integral_congr_ae (g := fun _ => hi - lo) (ae_U.mono fun z hz => w z.1 hz.1)]; simp
  rw [e]
  exact ⟨rfl, by linarith, fun x hx => by rw [w x hx, div_self (by linarith)]; simp⟩

/-- **The area of a box in a cut band**: the mean width is a difference of tangents, up to `κ` if a cut direction lies in the box. -/
theorem mean_wid_tan {lo hi c a κ : ℝ} (ha : 0 < a) (hlh : lo ≤ hi) (h0 : -(Real.pi / 2) < c - a) (h1 : c + a < Real.pi / 2)
    (h : ∀ x : ℝ, |x| ≤ 1 → lo - κ ≤ (Real.cos (c + a * x) ^ 2)⁻¹ ∧ (Real.cos (c + a * x) ^ 2)⁻¹ ≤ hi + κ) (hκ : 0 ≤ κ) :
    |∫ z, wid lo hi (c + a * z.1) ∂U - ((Real.tan (c + a) - Real.tan (c - a)) / (2 * a) - lo)| ≤ κ := by
  have cp : ∀ x : ℝ, |x| ≤ 1 → 0 < Real.cos (c + a * x) := fun x hx => by
    have := abs_le.1 ((mul_box (c := a) hx).trans_eq (abs_of_pos ha))
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have m1 : Measurable fun z : ℝ × ℝ => wid lo hi (c + a * z.1) := (measurable_wid lo hi).comp ((measurable_fst.const_mul a).const_add c)
  have m2 : Measurable fun z : ℝ × ℝ => (Real.cos (c + a * z.1) ^ 2)⁻¹ - lo :=
    ((Real.measurable_cos.comp ((measurable_fst.const_mul a).const_add c)).pow_const 2).inv.sub_const lo
  have i1 : Integrable (fun z : ℝ × ℝ => wid lo hi (c + a * z.1)) U := intU (C := hi - lo) m1 fun z _ _ => by
    rw [abs_of_nonneg (wid_nonneg _ _ _)]; exact wid_le hlh _
  have i2 : Integrable (fun z : ℝ × ℝ => (Real.cos (c + a * z.1) ^ 2)⁻¹ - lo) U := intU (C := hi - lo + κ) m2 fun z hz _ => by
    have := h z.1 hz; rw [abs_le]; constructor <;> linarith
  have near : |∫ z, (wid lo hi (c + a * z.1) - ((Real.cos (c + a * z.1) ^ 2)⁻¹ - lo)) ∂U| ≤ κ := absU fun z hz _ => by
    have := h z.1 hz
    exact wid_near hlh (by rw [sub_self, abs_zero]; exact hκ) (by linarith) (by linarith)
  rw [isub (fun z : ℝ × ℝ => wid lo hi (c + a * z.1)) _ i1 i2] at near
  have key : ∫ z, ((Real.cos (c + a * z.1) ^ 2)⁻¹ - lo) ∂U = (Real.tan (c + a) - Real.tan (c - a)) / (2 * a) - lo := by
    have d : ∀ x ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt (fun x => Real.tan (c + a * x) / a - lo * x) ((Real.cos (c + a * x) ^ 2)⁻¹ - lo) x := fun x hx => by
      rw [Set.uIcc_of_le (by norm_num)] at hx
      have c0 := (cp x (abs_le.2 hx)).ne'
      have l : HasDerivAt (fun x : ℝ => c + a * x) a x := (((hasDerivAt_id x).const_mul a).const_add c).congr_deriv (by ring)
      have t := ((Real.hasDerivAt_tan c0).comp x l).div_const a
      exact (t.sub ((hasDerivAt_id x).const_mul lo)).congr_deriv (by field_simp)
    have ii : IntervalIntegrable (fun x : ℝ => (Real.cos (c + a * x) ^ 2)⁻¹ - lo) volume (-1) 1 := by
      refine ContinuousOn.intervalIntegrable fun x hx => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hx
      have c0 := (cp x (abs_le.2 hx)).ne'
      have : ContinuousAt (fun x : ℝ => (Real.cos (c + a * x) ^ 2)⁻¹ - lo) x := by
        refine ContinuousAt.sub (ContinuousAt.inv₀ ?_ (pow_ne_zero 2 c0)) continuousAt_const
        exact (by fun_prop : Continuous fun x : ℝ => Real.cos (c + a * x) ^ 2).continuousAt
      exact this.continuousWithinAt
    rw [integral_U i2]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt d ii]
    rw [show c + a * (-1) = c - a by ring, show c + a * 1 = c + a by ring]
    field_simp; ring
  rwa [key] at near

/-! ### Weights -/

/-- the areas of the pieces add up -/
theorem area_sum {ι : Type*} (B : Finset ι) {S : Set PQ} {Q : ι → Set PQ} (hS : MeasurableSet S) (hQ : ∀ b ∈ B, MeasurableSet (Q b)) (hfin : volume S ≠ ⊤)
    (hQf : ∀ b ∈ B, volume (Q b) ≠ ⊤) (hc : ∀ᵐ y : PQ, S.indicator (fun _ => (1 : ℝ)) y = ∑ b ∈ B, (Q b).indicator (fun _ => (1 : ℝ)) y) :
    volume.real S = ∑ b ∈ B, volume.real (Q b) := by
  have i : ∀ {T : Set PQ}, MeasurableSet T → volume T ≠ ⊤ → Integrable (T.indicator fun _ => (1 : ℝ)) volume := fun hT hf =>
    (integrable_indicator_iff hT).2 (integrableOn_const hf)
  have e : ∀ {T : Set PQ}, MeasurableSet T → volume.real T = ∫ y, T.indicator (fun _ => (1 : ℝ)) y := fun hT => by
    rw [integral_indicator hT]; simp
  rw [e hS, integral_congr_ae hc, integral_finsetSum _ fun b hb => i (hQ b hb) (hQf b hb)]
  exact sum_congr rfl fun b hb => (e (hQ b hb)).symm

/-- **Weights**: the true areas `g b * W b` (`g b` = product of the sides, `W b` = mean width) and the rational ones `g b * V b`. -/
theorem weight_near {ι : Type*} (B : Finset ι) {g W V ω : ι → ℝ} (hg : ∀ b ∈ B, 0 ≤ g b) (hV : ∀ b ∈ B, 0 ≤ V b) (hW : ∀ b ∈ B, |W b - V b| ≤ ω b)
    (hpos : 0 < ∑ b ∈ B, g b * V b - ∑ b ∈ B, g b * ω b) {b : ι} (hb : b ∈ B) :
    |g b * W b / (∑ b ∈ B, g b * W b) - g b * V b / (∑ b ∈ B, g b * V b)| ≤
      (g b * ω b + g b * V b / (∑ b ∈ B, g b * V b) * ∑ b ∈ B, g b * ω b) / (∑ b ∈ B, g b * V b - ∑ b ∈ B, g b * ω b) := by
  obtain ⟨SV, hSV⟩ : ∃ s, s = ∑ b ∈ B, g b * V b := ⟨_, rfl⟩
  obtain ⟨SW, hSW⟩ : ∃ s, s = ∑ b ∈ B, g b * W b := ⟨_, rfl⟩
  obtain ⟨Sω, hSω⟩ : ∃ s, s = ∑ b ∈ B, g b * ω b := ⟨_, rfl⟩
  have d : |SW - SV| ≤ Sω := by
    rw [hSW, hSV, hSω, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b hb => ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (hg b hb)]; exact mul_le_mul_of_nonneg_left (hW b hb) (hg b hb)
  rw [← hSV, ← hSω] at hpos
  rw [← hSV, ← hSW, ← hSω]
  have ω0 : 0 ≤ Sω := (abs_nonneg _).trans d
  have d' := abs_le.1 d
  have W0 : 0 < SW := by linarith
  have V0 : 0 < SV := by linarith
  obtain ⟨v, hv⟩ : ∃ v, v = g b * V b / SV := ⟨_, rfl⟩
  have v0 : 0 ≤ v := by rw [hv]; exact div_nonneg (mul_nonneg (hg b hb) (hV b hb)) V0.le
  have e : g b * W b / SW - v = (g b * (W b - V b) + v * (SV - SW)) / SW := by
    have : g b * V b = v * SV := by rw [hv]; field_simp
    rw [eq_div_iff W0.ne', sub_mul, div_mul_cancel₀ _ W0.ne']; linear_combination this
  rw [← hv, e, abs_div, abs_of_pos W0]
  have n0 : 0 ≤ g b * ω b + v * Sω := add_nonneg (mul_nonneg (hg b hb) ((abs_nonneg _).trans (hW b hb))) (mul_nonneg v0 ω0)
  refine (div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add ?_ ?_)) W0.le).trans (div_le_div_of_nonneg_left n0 hpos (by linarith))
  · rw [abs_mul, abs_of_nonneg (hg b hb)]; exact mul_le_mul_of_nonneg_left (hW b hb) (hg b hb)
  · rw [abs_mul, abs_of_nonneg v0, abs_sub_comm]; exact mul_le_mul_of_nonneg_left d v0

/-- **Rational weights** in a decomposition: the change is released where the string is not `0`. -/
theorem dec_reweight {ι : Type*} (B : Finset ι) {n : ℕ} {a dl rs : ℤ → ℝ} {A : ι → ℤ → ℝ} {w v e : ι → ℝ} (he : ∀ b ∈ B, |w b - v b| ≤ e b)
    (h : Dec n a (fun i => ∑ b ∈ B, w b * A b i) dl rs) : Dec n a (fun i => ∑ b ∈ B, v b * A b i) dl fun i => rs i + ∑ b ∈ B, e b * |A b i| := by
  obtain ⟨E, ρ, pE, H⟩ := h
  refine ⟨E, fun i => ρ i + ∑ b ∈ B, (w b - v b) * A b i, pE, fun i => ⟨?_, (H i).2.1, ?_⟩⟩
  · beta_reduce
    rw [(H i).1]
    have : ∑ b ∈ B, w b * A b i = ∑ b ∈ B, v b * A b i + ∑ b ∈ B, (w b - v b) * A b i := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun b _ => by ring
    linarith
  · refine (abs_add_le _ _).trans (add_le_add (H i).2.2 ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b hb => ?_)))
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (he b hb) (abs_nonneg _)

end SigmaFifteen.Model
