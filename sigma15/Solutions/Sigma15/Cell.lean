import Solutions.Sigma15.Avg
import Solutions.Sigma15.Sector
import Solutions.Sigma15.Tile
import Mathlib.Probability.ConditionalProbability
/-!
# From strings to the facts: the pair term and the one-partner term on a pair of cells of distances

`I` lists the bins (regions `R i` of directions and levels in the half sector, with band `lb i`).
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen
open MeasureTheory SigmaFourteen Finset Tile

/-- the normalized area on `R` -/
abbrev nu (R : Set PQ) : Measure PQ := ProbabilityTheory.cond volume R

/-- `D` or `N` of a partner at distance `r` as a function of the rotation (in turns) and of the point of `R`. -/
def fam (R : Set PQ) (a : Fin 2) (r t : ℝ) : PQ → ℝ := R.indicator (fDN a (circ r (2 * Real.pi * t)))

theorem circ_meas (r : ℝ) : Measurable fun t : ℝ => circ r (2 * Real.pi * t) :=
  (PartA2.continuous_circ r).measurable.comp (measurable_const.mul measurable_id)

theorem fDN_mem {a : Fin 2} {x y : PQ} (hy : 1 ≤ nsq y) : 0 ≤ fDN a x y ∧ fDN a x y ≤ 1 := by
  have h : fN x y ≤ fM x y := by
    unfold fN fM
    by_cases h : y ∈ W x
    · rw [if_pos h, if_pos (W_subset_WM hy h)]
    · rw [if_neg h]; split_ifs <;> norm_num
  have h1 : 0 ≤ fN x y ∧ fN x y ≤ 1 := by unfold fN; split_ifs <;> norm_num
  have h2 : fM x y ≤ 1 := by unfold fM; split_ifs <;> norm_num
  unfold fDN; split_ifs
  · constructor <;> linarith [h1.1]
  · exact h1

theorem ind_fam {R : Set PQ} (hR : MeasurableSet R) (h1 : ∀ y ∈ R, 1 ≤ nsq y) (a : Fin 2) (r : ℝ) : Ind (fam R a r) where
  meas := by
    have e : Function.uncurry (fam R a r) = (Prod.snd ⁻¹' R).indicator (fun z : ℝ × PQ => fDN a (circ r (2 * Real.pi * z.1)) z.2) := by
      ext ⟨t, y⟩; by_cases h : y ∈ R <;> simp [fam, Set.indicator, h]
    rw [e]
    exact ((good_fDN a).meas.comp (((circ_meas r).comp measurable_fst).prodMk measurable_snd)).indicator (measurable_snd hR)
  nonneg t y := Set.indicator_nonneg (fun y hy => (fDN_mem (h1 y hy)).1) y
  le_one t y := Set.indicator_le' (fun y hy => (fDN_mem (h1 y hy)).2) (fun _ _ => zero_le_one) y
  per t y := by
    unfold fam
    rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring, PartA2.circ_periodic]

/-- integrals over a region as means -/
theorem integral_nu {R : Set PQ} (hR : MeasurableSet R) (hfin : volume R ≠ ⊤) (F : PQ → ℝ) :
    ∫ y in R, F y = volume.real R * ∫ y, R.indicator F y ∂nu R := by
  rw [nu, ProbabilityTheory.cond, integral_smul_measure, integral_indicator hR, Measure.restrict_restrict hR, Set.inter_self]
  by_cases h0 : volume R = 0
  · rw [Measure.restrict_eq_zero.2 h0]; simp
  · have : volume.real R ≠ 0 := by simp [Measure.real, ENNReal.toReal_eq_zero_iff, h0, hfin]
    rw [ENNReal.toReal_inv, smul_eq_mul, ← mul_assoc]
    change _ = volume.real R * (volume.real R)⁻¹ * _
    rw [mul_inv_cancel₀ this, one_mul]

theorem half2_eq {R : Set PQ} (hR : MeasurableSet R) (hfin : volume R ≠ ⊤) (a a' : Fin 2) (r s θ : ℝ) :
    half2 (fDN a) (fDN a') R r s (2 * Real.pi * θ) = volume.real R * cor (nu R) (fam R a r) (fam R a' s) θ := by
  unfold half2 cor
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [integral_nu hR hfin]
  congr 2
  ext y
  by_cases h : y ∈ R <;> simp [fam, h, mul_add]

theorem half1_eq {R : Set PQ} (hR : MeasurableSet R) (hfin : volume R ≠ ⊤) (h1 : ∀ y ∈ R, 1 ≤ nsq y) (r : ℝ) :
    half1 fN R r = volume.real R * (∫ t in (0 : ℝ)..1, ∫ y, fam R 1 r t y ∂nu R) ∧
    half1 fM R r = volume.real R * ((∫ t in (0 : ℝ)..1, ∫ y, fam R 0 r t y ∂nu R) + ∫ t in (0 : ℝ)..1, ∫ y, fam R 1 r t y ∂nu R) := by
  have g : ∀ a, ∫ t in (0 : ℝ)..1, ∫ y in R, fDN a (circ r (2 * Real.pi * t)) y =
      volume.real R * ∫ t in (0 : ℝ)..1, ∫ y, fam R a r t y ∂nu R := fun a => by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => integral_nu hR hfin _
  have : IsFiniteMeasure (volume.restrict R) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin.lt_top⟩
  have bd : ∀ a (x : PQ), Integrable (fDN a x) (volume.restrict R) := fun a x =>
    Integrable.of_bound ((good_fDN a).meas.comp measurable_prodMk_left).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun y => by simpa using (good_fDN a).bd x y)
  have ii : ∀ a, IntervalIntegrable (fun t : ℝ => ∫ y in R, fDN a (circ r (2 * Real.pi * t)) y) volume 0 1 := fun a => by
    have hm : Measurable fun t : ℝ => ∫ y in R, fDN a (circ r (2 * Real.pi * t)) y :=
      (StronglyMeasurable.integral_prod_right' (f := fun z : ℝ × PQ => fDN a (circ r (2 * Real.pi * z.1)) z.2)
        ((good_fDN a).meas.comp (((circ_meas r).comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable).measurable
    refine (intervalIntegrable_const (c := volume.real R)).mono_fun hm.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    have := norm_integral_le_of_norm_le_const (μ := volume.restrict R) (C := 1) (f := fDN a (circ r (2 * Real.pi * t)))
      (Filter.Eventually.of_forall fun y => by simpa using (good_fDN a).bd (circ r (2 * Real.pi * t)) y)
    simpa [abs_of_nonneg (measureReal_nonneg (μ := (volume : Measure PQ)) (s := R))] using this
  constructor
  · rw [← g 1]; unfold half1; simp [fDN]
  · rw [mul_add, ← g 0, ← g 1, ← intervalIntegral.integral_add (ii 0) (ii 1)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [← integral_add (bd 0 _) (bd 1 _)]
    simp [fDN]

/-- The bins of the half bands. -/
structure Bins {ι : Type*} (L : ℕ) (b : ℕ → ℝ) (I : Finset ι) (R : ι → Set PQ) (lb : ι → ℕ) : Prop where
  meas : ∀ i ∈ I, MeasurableSet (R i)
  hex : ∀ i ∈ I, R i ⊆ Hex
  lo : ∀ i ∈ I, ∀ y ∈ R i, 1 ≤ nsq y
  band : ∀ i ∈ I, lb i < L
  cover : ∀ l < L, ∀ᵐ y : PQ, (HalfBand b l).indicator (fun _ => (1 : ℝ)) y =
    ∑ i ∈ I with lb i = l, (R i).indicator (fun _ => (1 : ℝ)) y

variable {ι : Type*} {L : ℕ} {b : ℕ → ℝ} {I : Finset ι} {R : ι → Set PQ} {lb : ι → ℕ}

theorem Bins.fin (H : Bins L b I R lb) {i : ι} (hi : i ∈ I) : volume (R i) ≠ ⊤ := PartA2.ne_top_of_subset (H.hex i hi)

theorem measurableSet_HalfBand' (b : ℕ → ℝ) (l : ℕ) : MeasurableSet (HalfBand b l) :=
  (measurableSet_Band b l).inter PartC1.measurableSet_Sec

/-- An integral over a half band is the sum over its bins. -/
theorem Bins.integral (H : Bins L b I R lb) {l : ℕ} (hl : l < L) {F : PQ → ℝ} (hF : Measurable F) (hb : ∀ y, |F y| ≤ 1) :
    ∫ y in HalfBand b l, F y = ∑ i ∈ I with lb i = l, ∫ y in R i, F y := by
  have hi : ∀ i ∈ I.filter (lb · = l), Integrable ((R i).indicator F) := fun i hi =>
    have hi := (mem_filter.1 hi).1
    (integrable_indicator_iff (H.meas i hi)).2 (Measure.integrableOn_of_bounded (M := 1) (H.fin hi) hF.aestronglyMeasurable
      (Filter.Eventually.of_forall hb))
  rw [← integral_indicator (measurableSet_HalfBand' b l), sum_congr rfl fun i hi' =>
    (integral_indicator (f := F) (H.meas i (mem_filter.1 hi').1)).symm, ← integral_finsetSum _ hi]
  refine integral_congr_ae ((H.cover l hl).mono fun y hy => ?_)
  have e : ∀ S : Set PQ, S.indicator F y = S.indicator (fun _ => (1 : ℝ)) y * F y := fun S => by
    by_cases h : y ∈ S <;> simp [h]
  simp only [e]
  rw [hy, sum_mul]

theorem Bins.half2 (H : Bins L b I R lb) {l : ℕ} (hl : l < L) (a a' : Fin 2) (r s θ : ℝ) :
    half2 (fDN a) (fDN a') (HalfBand b l) r s θ = ∑ i ∈ I with lb i = l, SigmaFifteen.half2 (fDN a) (fDN a') (R i) r s θ := by
  unfold SigmaFifteen.half2
  have hm : ∀ x : PQ, Measurable (fDN a x) := fun x => (good_fDN a).meas.comp measurable_prodMk_left
  have hm' : ∀ x : PQ, Measurable (fDN a' x) := fun x => (good_fDN a').meas.comp measurable_prodMk_left
  rw [← intervalIntegral.integral_finsetSum]
  · exact intervalIntegral.integral_congr fun t _ => H.integral hl ((hm _).mul (hm' _)) fun y => (good_fDN a).mul_bd (good_fDN a') _ _ y
  · intro i hi
    have hi := (mem_filter.1 hi).1
    have : IsFiniteMeasure (volume.restrict (R i)) := ⟨by rw [Measure.restrict_apply_univ]; exact (H.fin hi).lt_top⟩
    have hm : Measurable fun t : ℝ => ∫ y in R i, fDN a (circ r (2 * Real.pi * t)) y * fDN a' (circ s (2 * Real.pi * t + θ)) y := by
      have h1 : Measurable fun z : ℝ × PQ => (circ r (2 * Real.pi * z.1), z.2) := ((circ_meas r).comp measurable_fst).prodMk measurable_snd
      have h2 : Measurable fun z : ℝ × PQ => (circ s (2 * Real.pi * z.1 + θ), z.2) :=
        ((PartA2.continuous_circ s).measurable.comp ((measurable_fst.const_mul _).add_const θ)).prodMk measurable_snd
      exact (StronglyMeasurable.integral_prod_right' (((good_fDN a).meas.comp h1).mul ((good_fDN a').meas.comp h2)).stronglyMeasurable).measurable
    refine (intervalIntegrable_const (c := volume.real (R i))).mono_fun hm.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    have := norm_integral_le_of_norm_le_const (μ := volume.restrict (R i)) (C := 1)
      (Filter.Eventually.of_forall fun y => (good_fDN a).mul_bd (good_fDN a') (circ r (2 * Real.pi * t)) (circ s (2 * Real.pi * t + θ)) y)
    simpa [abs_of_nonneg (measureReal_nonneg (μ := (volume : Measure PQ)) (s := R i))] using this

theorem sum_bands (H : Bins L b I R lb) (G : ℕ → ι → ℝ) :
    ∑ l ∈ range L, ∑ i ∈ I with lb i = l, G l i = ∑ i ∈ I, G (lb i) i := by
  rw [← sum_fiberwise_of_maps_to (g := lb) (t := range L) fun i hi => mem_range.2 (H.band i hi)]
  refine sum_congr rfl fun l _ => sum_congr rfl fun i hi => ?_
  rw [(mem_filter.1 hi).2]

/-- **The pair term from the bins**; the angle in turns. -/
theorem Vterm_eq (H : Bins L b I R lb) (hb : ∀ l, 0 < b l) (q : ℕ → Quad) (r s θ : ℝ) :
    Vterm L b q r s (2 * Real.pi * θ) = ∑ i ∈ I, 6 * volume.real (R i) * ∑ a, ∑ a', (q (lb i)).K a a' *
      (cor (nu (R i)) (fam (R i) a r) (fam (R i) a' s) θ + cor (nu (R i)) (fam (R i) a r) (fam (R i) a' s) (-θ)) := by
  rw [← sum_bands H fun l i => 6 * volume.real (R i) * ∑ a, ∑ a', (q l).K a a' *
      (cor (nu (R i)) (fam (R i) a r) (fam (R i) a' s) θ + cor (nu (R i)) (fam (R i) a r) (fam (R i) a' s) (-θ))]
  unfold Vterm
  refine sum_congr rfl fun l hl => ?_
  have hl := mem_range.1 hl
  have e : ∀ a a', mean2 (fDN a) (fDN a') (Band b l) r s (2 * Real.pi * θ) = ∑ i ∈ I with lb i = l, 6 * volume.real (R i) *
      (cor (nu (R i)) (fam (R i) a r) (fam (R i) a' s) θ + cor (nu (R i)) (fam (R i) a r) (fam (R i) a' s) (-θ)) := by
    intro a a'
    rw [mean2_eq_half b l (hb l), H.half2 hl, H.half2 hl, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi := (mem_filter.1 hi).1
    rw [show -(2 * Real.pi * θ) = 2 * Real.pi * (-θ) by ring, half2_eq (H.meas i hi) (H.fin hi), half2_eq (H.meas i hi) (H.fin hi)]
    ring
  simp only [e, Fin.sum_univ_two, mul_sum]
  simp only [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- **The one-partner term from the bins.** -/
theorem Sterm_eq (H : Bins L b I R lb) (hb : ∀ l, 0 < b l) (q : ℕ → Quad) (r : ℝ) :
    Sterm L b q r = ∑ i ∈ I, 12 * volume.real (R i) *
      (((q (lb i)).cM + (q (lb i)).cMM : ℝ) * (∫ t in (0 : ℝ)..1, ∫ y, fam (R i) 0 r t y ∂nu (R i)) +
        ((q (lb i)).cM + (q (lb i)).cMM + (q (lb i)).cN + (q (lb i)).cMN + (q (lb i)).cNN : ℝ) *
          ∫ t in (0 : ℝ)..1, ∫ y, fam (R i) 1 r t y ∂nu (R i)) := by
  rw [← sum_bands H fun l i => 12 * volume.real (R i) *
      (((q l).cM + (q l).cMM : ℝ) * (∫ t in (0 : ℝ)..1, ∫ y, fam (R i) 0 r t y ∂nu (R i)) +
        ((q l).cM + (q l).cMM + (q l).cN + (q l).cMN + (q l).cNN : ℝ) * ∫ t in (0 : ℝ)..1, ∫ y, fam (R i) 1 r t y ∂nu (R i))]
  unfold Sterm
  refine sum_congr rfl fun l hl => ?_
  have hl := mem_range.1 hl
  have gen : ∀ f : PQ → PQ → ℝ, Good f → half1 f (HalfBand b l) r = ∑ i ∈ I with lb i = l, half1 f (R i) r := by
    intro f hf
    unfold half1
    rw [← intervalIntegral.integral_finsetSum]
    · exact intervalIntegral.integral_congr fun t _ => H.integral hl (hf.meas.comp measurable_prodMk_left) fun y => hf.bd _ y
    · intro i hi
      have hi := (mem_filter.1 hi).1
      have : IsFiniteMeasure (volume.restrict (R i)) := ⟨by rw [Measure.restrict_apply_univ]; exact (H.fin hi).lt_top⟩
      have hm : Measurable fun t : ℝ => ∫ y in R i, f (circ r (2 * Real.pi * t)) y :=
        (StronglyMeasurable.integral_prod_right' (f := fun z : ℝ × PQ => f (circ r (2 * Real.pi * z.1)) z.2)
          (hf.meas.comp (((circ_meas r).comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable).measurable
      refine (intervalIntegrable_const (c := volume.real (R i))).mono_fun hm.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
      have := norm_integral_le_of_norm_le_const (μ := volume.restrict (R i)) (C := 1) (f := f (circ r (2 * Real.pi * t)))
        (Filter.Eventually.of_forall fun y => by simpa using hf.bd (circ r (2 * Real.pi * t)) y)
      simpa [abs_of_nonneg (measureReal_nonneg (μ := (volume : Measure PQ)) (s := R i))] using this
  rw [(mean1_eq_half b l (hb l) r).1, (mean1_eq_half b l (hb l) r).2, gen fM good_fM, gen fN good_fN]
  simp only [mul_sum]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hi := (mem_filter.1 hi).1
  obtain ⟨e1, e2⟩ := half1_eq (H.meas i hi) (H.fin hi) (H.lo i hi) r
  rw [e1, e2]; ring

/-! ### The bound of the pair term -/

/-- The bound of the pair term from bounds `B i a a'` for each bin and each of the four products. -/
theorem neg_Vterm_le (H : Bins L b I R lb) (hb : ∀ l, 0 < b l) (q : ℕ → Quad) {κ r s θ : ℝ} (hκ : 0 ≤ κ) (B : ι → Fin 2 → Fin 2 → ℝ)
    (hB : ∀ i ∈ I, volume (R i) ≠ 0 → ∀ a a', -((q (lb i)).K a a' *
      (cor (nu (R i)) (fam (R i) a r) (fam (R i) a' s) θ + cor (nu (R i)) (fam (R i) a r) (fam (R i) a' s) (-θ))) ≤ B i a a') :
    -(κ * Vterm L b q r s (2 * Real.pi * θ)) ≤ κ * ∑ i ∈ I, 6 * volume.real (R i) * ∑ a, ∑ a', B i a a' := by
  rw [Vterm_eq H hb, ← mul_neg, ← sum_neg_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) hκ
  by_cases h0 : volume (R i) = 0
  · simp [Measure.real, h0]
  · rw [← mul_neg, ← sum_neg_distrib]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => ?_) (by positivity)
    rw [← sum_neg_distrib]
    exact sum_le_sum fun a' _ => hB i hi h0 a a'

/-- interpolation in the angle between the shifts `k` and `k + 1` -/
def ang (v : ℤ → ℝ) (k : ℤ) (g : ℝ) : ℝ := (1 - g) * v k + g * v (k + 1)

section terms
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} {f h : ℝ → ℝ → Ω → ℝ} {X Y : Str}

/-- One product, any sign of the coefficient, at the angle `(k + g) / n` and its negative. -/
theorem term_two (hn : 0 < n) {J J' : Set ℝ} (hX : X.Holds J μ n f) (hY : Y.Holds J' μ n h) {p p' g : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hp' : p' ∈ Set.Icc (0 : ℝ) 1) (hJ : p ∈ J) (hJ' : p' ∈ J') (hg : g ∈ Set.Icc (0 : ℝ) 1) (k : ℤ) (K : ℝ) :
    -(K * (cor μ (f p) (h p') ((k + g) / n) + cor μ (f p) (h p') (-((k + g) / n)))) ≤
      -(K * (ang (Tile.main n X Y p p') k g + ang (Tile.main n X Y p p') (-k - 1) (1 - g))) +
        |K| * ((dcor n X.w Y.wt k + dcor n X.w Y.wt (-k - 1)) + (ang (lin n X Y) k g + ang (lin n X Y) (-k - 1) (1 - g))) := by
  have h1 := cor_abs μ hn hX hY hp hp' hJ hJ' hg k
  have h2 := cor_abs μ hn hX hY hp hp' hJ hJ' (g := 1 - g) ⟨by linarith [hg.2], by linarith [hg.1]⟩ (-k - 1)
  rw [show (((-k - 1 : ℤ) : ℝ) + (1 - g)) / n = -((k + g) / n) by push_cast; ring] at h2
  have h3 := (abs_add_le _ _).trans (add_le_add h1 h2)
  have h4 := mul_le_mul_of_nonneg_left h3 (abs_nonneg K)
  rw [← abs_mul] at h4
  have h5 := neg_abs_le (K * ((cor μ (f p) (h p') ((k + g) / n) - ((1 - g) * Tile.main n X Y p p' k + g * Tile.main n X Y p p' (k + 1))) +
    (cor μ (f p) (h p') (-((k + g) / n)) - ((1 - (1 - g)) * Tile.main n X Y p p' (-k - 1) + (1 - g) * Tile.main n X Y p p' (-k - 1 + 1)))))
  unfold ang
  linarith

/-- One product with a nonnegative coefficient: the smaller covariance factors. -/
theorem term_one (hn : 0 < n) {J J' : Set ℝ} (hX : X.Holds J μ n f) (hY : Y.Holds J' μ n h) {p p' g : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hp' : p' ∈ Set.Icc (0 : ℝ) 1) (hJ : p ∈ J) (hJ' : p' ∈ J') (hg : g ∈ Set.Icc (0 : ℝ) 1) (k : ℤ) {K : ℝ} (hK : 0 ≤ K) :
    -(K * (cor μ (f p) (h p') ((k + g) / n) + cor μ (f p) (h p') (-((k + g) / n)))) ≤
      -(K * (ang (Tile.main n X Y p p') k g + ang (Tile.main n X Y p p') (-k - 1) (1 - g))) +
        K * ((dcor n X.w3 Y.w3t k + dcor n X.w3 Y.w3t (-k - 1)) + (ang (lin n X Y) k g + ang (lin n X Y) (-k - 1) (1 - g))) := by
  have h1 := cor_ge μ hn hX hY hp hp' hJ hJ' hg k
  have h2 := cor_ge μ hn hX hY hp hp' hJ hJ' (g := 1 - g) ⟨by linarith [hg.2], by linarith [hg.1]⟩ (-k - 1)
  rw [show (((-k - 1 : ℤ) : ℝ) + (1 - g)) / n = -((k + g) / n) by push_cast; ring] at h2
  have h4 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hK
  unfold ang
  linarith

omit [IsProbabilityMeasure μ] in
/-- B6: a product with a nonnegative coefficient may be dropped. -/
theorem term_drop {u v : ℝ → Ω → ℝ} (hu : Ind u) (hv : Ind v) (θ : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    -(K * (cor μ u v θ + cor μ u v (-θ))) ≤ 0 := by
  have : ∀ θ, 0 ≤ cor μ u v θ := fun θ => intervalIntegral.integral_nonneg zero_le_one fun t _ =>
    integral_nonneg fun ω => mul_nonneg (hu.nonneg _ _) (hv.nonneg _ _)
  have := mul_nonneg hK (add_nonneg (this θ) (this (-θ)))
  linarith
end terms

/-! ### Digits of `D` and `N` -/

theorem dig_fam {R : Set PQ} (hR : MeasurableSet R) (h0 : volume R ≠ 0) (hfin : volume R ≠ ⊤) (n : ℕ) (r x : ℝ) :
    dig (nu R) n (fam R 1 r) x = dig (nu R) n (fun t y => fN (circ r (2 * Real.pi * t)) y) x ∧
    dig (nu R) n (fam R 0 r) x = dig (nu R) n (fun t y => fM (circ r (2 * Real.pi * t)) y) x -
      dig (nu R) n (fun t y => fN (circ r (2 * Real.pi * t)) y) x := by
  have : IsProbabilityMeasure (nu R) := ProbabilityTheory.cond_isProbabilityMeasure_of_finite h0 hfin
  have ae : ∀ᵐ y ∂nu R, y ∈ R := ProbabilityTheory.ae_cond_mem hR
  have e : ∀ a t, ∫ y, fam R a r t y ∂nu R = ∫ y, fDN a (circ r (2 * Real.pi * t)) y ∂nu R := fun a t =>
    integral_congr_ae (ae.mono fun y hy => by simp [fam, hy])
  have bd : ∀ {f : PQ → PQ → ℝ}, Good f → ∀ x : PQ, Integrable (f x) (nu R) := fun hf x =>
    Integrable.of_bound (hf.meas.comp measurable_prodMk_left).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun y => by simpa using hf.bd x y)
  have ii : ∀ {f : PQ → PQ → ℝ}, Good f → IntervalIntegrable (fun τ : ℝ => ∫ y, f (circ r (2 * Real.pi * ((x + τ) / n))) y ∂nu R) volume 0 1 := by
    intro f hf
    have h1 : Measurable fun z : ℝ × PQ => (circ r (2 * Real.pi * ((x + z.1) / n)), z.2) :=
      ((circ_meas r).comp ((measurable_fst.const_add x).div_const _)).prodMk measurable_snd
    have hm : Measurable fun τ : ℝ => ∫ y, f (circ r (2 * Real.pi * ((x + τ) / n))) y ∂nu R :=
      (StronglyMeasurable.integral_prod_right' (hf.meas.comp h1).stronglyMeasurable).measurable
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun hm.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    have := norm_integral_le_of_norm_le_const (μ := nu R) (C := 1) (f := f (circ r (2 * Real.pi * ((x + t) / n))))
      (Filter.Eventually.of_forall fun y => by simpa using hf.bd (circ r (2 * Real.pi * ((x + t) / n))) y)
    simpa using this
  unfold dig
  simp only [e]
  constructor
  · simp [fDN]
  · rw [← intervalIntegral.integral_sub (ii good_fM) (ii good_fN)]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    rw [← integral_sub (bd good_fM _) (bd good_fN _)]
    simp [fDN]

/-! ### A cell of distances -/

/-- the positions in the cell `[r₀, r₁]` at a positive distance -/
def pos (r₀ r₁ : ℝ) : Set ℝ := {p | p ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < (1 - p) * r₀ + p * r₁}

/-- The strings of all bins for both kinds `D` (`0`) and `N` (`1`) on the cell `[r₀, r₁]` of distances. In the first cell, `r₀ = 0`, nothing is asked at the distance `0`:
`m0` are any numbers that serve as the end of the chord. -/
def CellStr (n : ℕ) (I : Finset ι) (R : ι → Set PQ) (r₀ r₁ : ℝ) (X : ι → Fin 2 → Str) : Prop :=
  ∀ i ∈ I, volume (R i) ≠ 0 → ∀ a, (X i a).Holds (pos r₀ r₁) (nu (R i)) n fun p => fam (R i) a ((1 - p) * r₀ + p * r₁)

/-- the bound for any sign -/
def two (n : ℕ) (X Y : Str) (K p p' : ℝ) (k : ℤ) (g : ℝ) : ℝ :=
  -(K * (ang (Tile.main n X Y p p') k g + ang (Tile.main n X Y p p') (-k - 1) (1 - g))) +
    |K| * ((dcor n X.w Y.wt k + dcor n X.w Y.wt (-k - 1)) + (ang (lin n X Y) k g + ang (lin n X Y) (-k - 1) (1 - g)))
/-- the bound for a nonnegative coefficient -/
def one' (n : ℕ) (X Y : Str) (K p p' : ℝ) (k : ℤ) (g : ℝ) : ℝ :=
  -(K * (ang (Tile.main n X Y p p') k g + ang (Tile.main n X Y p p') (-k - 1) (1 - g))) +
    K * ((dcor n X.w3 Y.w3t k + dcor n X.w3 Y.w3t (-k - 1)) + (ang (lin n X Y) k g + ang (lin n X Y) (-k - 1) (1 - g)))

/-- `B` is one of the three bounds of a product: any sign, one-sided, dropped. -/
def Adm (n : ℕ) (X Y : Str) (K p p' : ℝ) (k : ℤ) (g B : ℝ) : Prop :=
  two n X Y K p p' k g ≤ B ∨ (0 ≤ K ∧ one' n X Y K p p' k g ≤ B) ∨ (0 ≤ K ∧ 0 ≤ B)

/-- **B5 for the pair term**: distances `r`, `s` in two cells, angle `2π(k + g)/n`. -/
theorem pair_cell (H : Bins L b I R lb) (hb : ∀ l, 0 < b l) (q : ℕ → Quad) {κ : ℝ} (hκ : 0 ≤ κ) {n : ℕ} (hn : 0 < n)
    {r₀ r₁ s₀ s₁ : ℝ} {X Y : ι → Fin 2 → Str} (hX : CellStr n I R r₀ r₁ X) (hY : CellStr n I R s₀ s₁ Y)
    {p p' g : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp' : p' ∈ Set.Icc (0 : ℝ) 1) (hg : g ∈ Set.Icc (0 : ℝ) 1) (k : ℤ)
    (hr : 0 < (1 - p) * r₀ + p * r₁) (hs : 0 < (1 - p') * s₀ + p' * s₁) (B : ι → Fin 2 → Fin 2 → ℝ)
    (hB : ∀ i ∈ I, ∀ a a', Adm n (X i a) (Y i a') ((q (lb i)).K a a') p p' k g (B i a a')) :
    -(κ * Vterm L b q ((1 - p) * r₀ + p * r₁) ((1 - p') * s₀ + p' * s₁) (2 * Real.pi * ((k + g) / n))) ≤
      κ * ∑ i ∈ I, 6 * volume.real (R i) * ∑ a, ∑ a', B i a a' := by
  refine neg_Vterm_le H hb q hκ B fun i hi h0 a a' => ?_
  have : IsProbabilityMeasure (nu (R i)) := ProbabilityTheory.cond_isProbabilityMeasure_of_finite h0 (H.fin hi)
  have hf := hX i hi h0 a
  have hh := hY i hi h0 a'
  rcases hB i hi a a' with h1 | ⟨hK, h1⟩ | ⟨hK, h1⟩
  · exact (term_two _ hn hf hh hp hp' ⟨hp, hr⟩ ⟨hp', hs⟩ hg k _).trans h1
  · exact (term_one _ hn hf hh hp hp' ⟨hp, hr⟩ ⟨hp', hs⟩ hg k hK).trans h1
  · exact (term_drop _ (hf.ind p ⟨hp, hr⟩) (hh.ind p' ⟨hp', hs⟩) _ hK).trans h1

/-- the mean of a string between the ends of the cell -/
def smean (n : ℕ) (X : Str) (p : ℝ) : ℝ := (1 - p) * ((∑ i ∈ range n, X.m0 i) / n) + p * ((∑ i ∈ range n, X.m1 i) / n)

/-- **The one-partner term** on a cell of distances. -/
theorem one_cell (H : Bins L b I R lb) (hb : ∀ l, 0 < b l) (q : ℕ → Quad) {κ : ℝ} (hκ : 0 ≤ κ) {n : ℕ} (hn : 0 < n)
    {r₀ r₁ : ℝ} {X : ι → Fin 2 → Str} (hX : CellStr n I R r₀ r₁ X) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hr : 0 < (1 - p) * r₀ + p * r₁) (B : ι → Fin 2 → ℝ)
    (hB : ∀ i ∈ I, ∀ a, ∀ K : ℝ, K = (if a = 0 then ((q (lb i)).cM + (q (lb i)).cMM : ℝ) else
        ((q (lb i)).cM + (q (lb i)).cMM + (q (lb i)).cN + (q (lb i)).cMN + (q (lb i)).cNN : ℝ)) →
      -(K * smean n (X i a) p) + |K| * ((∑ j ∈ range n, (X i a).rs j) / n) ≤ B i a) :
    -(κ * Sterm L b q ((1 - p) * r₀ + p * r₁)) ≤ κ * ∑ i ∈ I, 12 * volume.real (R i) * ∑ a, B i a := by
  rw [Sterm_eq H hb, ← mul_neg, ← sum_neg_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) hκ
  by_cases h0 : volume (R i) = 0
  · simp [Measure.real, h0]
  have : IsProbabilityMeasure (nu (R i)) := ProbabilityTheory.cond_isProbabilityMeasure_of_finite h0 (H.fin hi)
  rw [← mul_neg, Fin.sum_univ_two]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have key : ∀ a, ∀ K : ℝ, -(K * ∫ t in (0 : ℝ)..1, ∫ y, fam (R i) a ((1 - p) * r₀ + p * r₁) t y ∂nu (R i)) ≤
      -(K * smean n (X i a) p) + |K| * ((∑ j ∈ range n, (X i a).rs j) / n) := by
    intro a K
    have h1 := mul_le_mul_of_nonneg_left (mean_abs (nu (R i)) hn (hX i hi h0 a) (p := p) ⟨hp, hr⟩) (abs_nonneg K)
    rw [← abs_mul] at h1
    have h2 := (neg_abs_le _).trans' (neg_le_neg h1)
    unfold smean
    linarith
  have h1 := (key 0 _).trans (hB i hi 0 _ rfl)
  have h2 := (key 1 _).trans (hB i hi 1 _ rfl)
  simp only [if_true, one_ne_zero, if_false] at h1 h2
  linarith

/-- An angle of `[0, π]` lies in one of the cells `0 ≤ k < n / 2`. -/
theorem angle_cell {n : ℕ} (hn : 0 < n) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi) :
    ∃ k : ℕ, ∃ g ∈ Set.Icc (0 : ℝ) 1, 2 * k ≤ n ∧ θ = 2 * Real.pi * (((k : ℤ) + g) / n) := by
  have hpi := Real.pi_pos
  have hn' : (0 : ℝ) < n := by positivity
  have hx : 0 ≤ n * θ / (2 * Real.pi) := by positivity
  refine ⟨⌊n * θ / (2 * Real.pi)⌋₊, n * θ / (2 * Real.pi) - ⌊n * θ / (2 * Real.pi)⌋₊,
    ⟨by linarith [Nat.floor_le hx], by linarith [Nat.lt_floor_add_one (n * θ / (2 * Real.pi))]⟩, ?_, ?_⟩
  · have h2 : n * θ / (2 * Real.pi) ≤ n / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith
    have h3 := (Nat.floor_le hx).trans h2
    have : (2 * ⌊n * θ / (2 * Real.pi)⌋₊ : ℝ) ≤ n := by linarith
    exact_mod_cast this
  · push_cast; field_simp; ring

/-- The area of a half band from its bins. -/
theorem Bins.volume (H : Bins L b I R lb) {l : ℕ} (hl : l < L) (hb : 0 < b l) :
    volume.real (Band b l) = 12 * ∑ i ∈ I with lb i = l, volume.real (R i) := by
  rw [volume_Band_eq_half b l hb]
  have := H.integral hl (F := fun _ => 1) measurable_const (by simp)
  simp only [setIntegral_const, smul_eq_mul, mul_one] at this
  rw [this]

end SigmaFifteen
