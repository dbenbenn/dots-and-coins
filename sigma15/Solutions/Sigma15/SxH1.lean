import Solutions.Sigma15.NumColC
/-!
# Halving the square of the coordinates
A random point with uniform coordinates `(x, y)` is the mixture of its two halves `x ≤ 0`, `x ≥ 0` (or `y`), in which the coordinates `2 x - s`, `s = - 1, 1`, are uniform again.
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Sx
open SigmaFifteen.Num MeasureTheory ProbabilityTheory SigmaFourteen Tile Rule

/-- `- 1` or `1` -/
def sd (s : Bool) : ℝ := if s then 1 else -1
/-- the half of the line -/
def J (s : Bool) : Set ℝ := {x | 0 ≤ sd s * x}
/-- from the half to the whole -/
def gh (s : Bool) (x : ℝ) : ℝ := 2 * x - sd s
theorem J_meas (s : Bool) : MeasurableSet (J s) := measurableSet_le measurable_const (by fun_prop)
theorem gh_meas (s : Bool) : Measurable (gh s) := by unfold gh; fun_prop

theorem vol_gh (s : Bool) (X : Set ℝ) : volume (gh s ⁻¹' X) = ENNReal.ofReal (1 / 2) * volume X := by
  have e : gh s ⁻¹' X = (fun x => 2 * x) ⁻¹' ((fun x => x + -sd s) ⁻¹' X) := by ext x; simp [gh, sub_eq_add_neg]
  rw [e, Real.volume_preimage_mul_left (by norm_num : (2 : ℝ) ≠ 0), measure_preimage_add_right]
  congr 2; norm_num
theorem Icc_J (s : Bool) : Set.Icc (-1 : ℝ) 1 ∩ J s = gh s ⁻¹' Set.Icc (-1) 1 := by
  ext x; cases s <;> simp only [J, gh, sd, Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq, Set.mem_preimage, if_true, if_false, Bool.false_eq_true] <;>
    constructor <;> intro h <;> refine ⟨?_, ?_⟩ <;> first | linarith [h.1.1, h.1.2, h.2] | linarith [h.1, h.2] | exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
theorem cond_J (s : Bool) : u1[|J s] = (volume : Measure ℝ)[|gh s ⁻¹' Set.Icc (-1) 1] := by
  unfold u1; rw [cond_cond_eq_cond_inter' measurableSet_Icc (J_meas s) (by simp), Icc_J]
theorem mp_gh (s : Bool) : MeasurePreserving (gh s) (u1[|J s]) u1 := by
  refine ⟨gh_meas s, ?_⟩
  ext B hB
  have c0 : ENNReal.ofReal (1 / 2) ≠ 0 := by simp
  have c1 : ENNReal.ofReal (1 / 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [Measure.map_apply (gh_meas s) hB, cond_J, cond_apply (gh_meas s measurableSet_Icc), ← Set.preimage_inter, vol_gh, vol_gh, u1, cond_apply measurableSet_Icc,
    ENNReal.mul_inv (Or.inl c0) (Or.inl c1), mul_mul_mul_comm, ENNReal.inv_mul_cancel c0 c1, one_mul]
theorem u1_J (s : Bool) : u1 (J s) = 2⁻¹ := by
  unfold u1
  rw [cond_apply measurableSet_Icc, Icc_J, vol_gh, Real.volume_Icc, show (1 : ℝ) - -1 = 2 by norm_num, mul_comm (ENNReal.ofReal _), ← mul_assoc,
    ENNReal.inv_mul_cancel (by simp) ENNReal.ofReal_ne_top, one_mul, one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
  simp

/-- the half of the square; `d`: in `x`, else in `y` -/
def JJ (d s : Bool) : Set (ℝ × ℝ) := if d then J s ×ˢ Set.univ else Set.univ ×ˢ J s
def ggh (d s : Bool) (z : ℝ × ℝ) : ℝ × ℝ := if d then (gh s z.1, z.2) else (z.1, gh s z.2)
theorem JJ_meas (d s : Bool) : MeasurableSet (JJ d s) := by
  unfold JJ; split_ifs
  · exact (J_meas s).prod MeasurableSet.univ
  · exact MeasurableSet.univ.prod (J_meas s)
theorem U_JJ (d s : Bool) : U (JJ d s) = 2⁻¹ := by
  unfold U JJ; split_ifs <;> rw [Measure.prod_prod, u1_J] <;> simp
instance (s : Bool) : IsProbabilityMeasure (u1[|J s]) := cond_isProbabilityMeasure (by rw [u1_J]; simp)
theorem cond_U (d s : Bool) : U[|JJ d s] = if d then (u1[|J s]).prod u1 else u1.prod (u1[|J s]) := by
  rw [ProbabilityTheory.cond, U_JJ]
  unfold U JJ; split_ifs
  · rw [ProbabilityTheory.cond, u1_J, Measure.prod_smul_left, ← Measure.prod_restrict, Measure.restrict_univ]
  · rw [ProbabilityTheory.cond, u1_J, Measure.prod_smul_right, ← Measure.prod_restrict, Measure.restrict_univ]
theorem mp_ggh (d s : Bool) : MeasurePreserving (ggh d s) (U[|JJ d s]) U := by
  rw [cond_U]; cases d
  · exact (MeasurePreserving.id u1).prod (mp_gh s)
  · exact (mp_gh s).prod (MeasurePreserving.id u1)

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {φ : Ω → ℝ × ℝ} (hφ : MeasurePreserving φ μ U)
/-- the half of the probability space -/
def hm (μ : Measure Ω) (φ : Ω → ℝ × ℝ) (d s : Bool) : Measure Ω := μ[|φ ⁻¹' JJ d s]
include hφ
theorem mu_JJ (d s : Bool) : μ (φ ⁻¹' JJ d s) = 2⁻¹ := by rw [hφ.measure_preimage (JJ_meas d s).nullMeasurableSet, U_JJ]
theorem hm_prob [IsFiniteMeasure μ] (d s : Bool) : IsProbabilityMeasure (hm μ φ d s) := cond_isProbabilityMeasure (by rw [mu_JJ hφ]; simp)
theorem hm_mp (d s : Bool) : MeasurePreserving (fun ω => ggh d s (φ ω)) (hm μ φ d s) U := by
  refine (mp_ggh d s).comp (g := ggh d s) (f := φ) ⟨hφ.measurable, ?_⟩
  unfold hm
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, mu_JJ hφ, U_JJ, Measure.map_smul, (hφ.restrict_preimage (JJ_meas d s)).map_eq]
theorem hm_int [IsFiniteMeasure μ] (d : Bool) {f : Ω → ℝ} (hf : Integrable f μ) : ∫ ω, f ω ∂μ = (∫ ω, f ω ∂hm μ φ d false + ∫ ω, f ω ∂hm μ φ d true) / 2 := by
  have m := fun s => hφ.measurable (JJ_meas d s)
  have e : ∀ s, ∫ ω, f ω ∂hm μ φ d s = 2 * ∫ ω in φ ⁻¹' JJ d s, f ω ∂μ := fun s => by
    unfold hm; rw [ProbabilityTheory.cond, integral_smul_measure, mu_JJ hφ]; simp
  have c : (φ ⁻¹' JJ d true)ᶜ ⊆ φ ⁻¹' JJ d false := fun ω h => by
    cases d <;> simp only [JJ, J, sd, Set.mem_compl_iff, Set.mem_preimage, Set.mem_prod, Set.mem_univ, Set.mem_ofPred_eq, true_and, and_true, if_true, if_false, Bool.false_eq_true] at h ⊢ <;> linarith
  have ae : ((φ ⁻¹' JJ d true)ᶜ : Set Ω) =ᵐ[μ] φ ⁻¹' JJ d false := by
    refine ae_eq_of_subset_of_measure_ge c ?_ (m true).compl.nullMeasurableSet (measure_ne_top _ _)
    have p : μ Set.univ = 1 := by have := hφ.measure_preimage (s := Set.univ) MeasurableSet.univ.nullMeasurableSet; rw [Set.preimage_univ] at this; exact this.trans (measure_univ (μ := U))
    rw [measure_compl (m true) (measure_ne_top _ _), mu_JJ hφ, mu_JJ hφ, p, ENNReal.one_sub_inv_two]
  rw [e, e, ← setIntegral_congr_set ae, ← integral_add_compl (m true) hf]; ring
theorem hm_dN [IsFiniteMeasure μ] (d : Bool) (n : ℕ) {E : Ω → PQ} (hE : Measurable E) (r : ℝ) (i : ℤ) :
    dN μ n E r i = (dN (hm μ φ d false) n E r i + dN (hm μ φ d true) n E r i) / 2 := by
  have I := ind01 r hE
  have key : ∀ (m : Measure Ω), IsProbabilityMeasure m → IntervalIntegrable (fun τ : ℝ => ∫ ω, fN (circ r (2 * Real.pi * ((i + τ) / n))) (E ω) ∂m) volume 0 1 := by
    intro m hm
    have hmeas : Measurable fun τ : ℝ => ∫ ω, fN (circ r (2 * Real.pi * ((i + τ) / n))) (E ω) ∂m := by
      have : StronglyMeasurable (Function.uncurry fun (τ : ℝ) ω => fN (circ r (2 * Real.pi * ((i + τ) / n))) (E ω)) :=
        (I.meas.comp (((measurable_const.add measurable_fst).div_const _).prodMk measurable_snd)).stronglyMeasurable
      exact this.integral_prod_right.measurable
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun τ => ?_)
    refine (norm_integral_le_of_norm_le_const (C := 1) (Filter.Eventually.of_forall fun ω => ?_)).trans (by simp)
    rw [Real.norm_eq_abs, abs_of_nonneg (I.nonneg _ _)]; exact I.le_one _ _
  unfold dN dig
  rw [← intervalIntegral.integral_add (key _ (hm_prob hφ d false)) (key _ (hm_prob hφ d true)), ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  refine hm_int hφ d ?_
  refine Integrable.of_bound (C := 1) (I.meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (I.nonneg _ _)]; exact I.le_one _ _
end

/-- from the whole to the half -/
def hh (d s : Bool) (x y : ℝ) : ℝ × ℝ := if d then ((sd s + x) / 2, y) else (x, (sd s + y) / 2)
/-- the triples of a half -/
def HS (d s : Bool) (S : Set (PQ × ℝ × ℝ)) : Set (PQ × ℝ × ℝ) := {t | |t.2.1| ≤ 1 ∧ |t.2.2| ≤ 1 ∧ (t.1, hh d s t.2.1 t.2.2) ∈ S}
theorem _root_.SigmaFifteen.Num.Law.half {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {S : Set (PQ × ℝ × ℝ)} {E : Ω → PQ} {φ : Ω → ℝ × ℝ} (h : Law μ S E φ) (d s : Bool) :
    Law (hm μ φ d s) (HS d s S) E fun ω => ggh d s (φ ω) := by
  refine ⟨h.meas, hm_mp h.law d s, ?_⟩
  have ac : hm μ φ d s ≪ μ := cond_absolutelyContinuous
  have m := (hm_mp h.law d s).quasiMeasurePreserving.ae ae_U
  filter_upwards [ac.ae_le h.mem, m] with ω h1 h2
  refine ⟨h2.1, h2.2, ?_⟩
  convert h1 using 2
  cases d <;> simp only [hh, ggh, gh, if_true, if_false, Bool.false_eq_true] <;> ext <;> simp
end SigmaFifteen.Sx
