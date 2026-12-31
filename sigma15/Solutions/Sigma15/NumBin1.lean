import Solutions.Sigma15.NumTab
/-!
# A bin in the hexagon: unions, areas, and the small triangles at the edge
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open MeasureTheory SigmaFourteen Rule Arcs

/-! ### The edge of the hexagon -/
/-- the level of the edge of the hexagon in the direction `u`, and its derivative -/
def sec2 (u : ℝ) : ℝ := (Real.cos u ^ 2)⁻¹
def bin_slp (u : ℝ) : ℝ := 2 * Real.sin u / Real.cos u ^ 3
theorem cos_ge {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ Real.pi / 6) : √3 / 2 ≤ Real.cos u := by
  rw [← Real.cos_pi_div_six]; exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) h1
theorem cos_pos6 {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ Real.pi / 6) : 0 < Real.cos u := lt_of_lt_of_le (by positivity) (cos_ge h0 h1)
theorem cos_anti {u v : ℝ} (h0 : 0 ≤ u) (h : u ≤ v) (h1 : v ≤ Real.pi / 6) : Real.cos v ≤ Real.cos u :=
  Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) h
theorem sec2_mono {u v : ℝ} (h0 : 0 ≤ u) (h : u ≤ v) (h1 : v ≤ Real.pi / 6) : sec2 u ≤ sec2 v := by
  have := cos_pos6 (h0.trans h) h1; have := cos_anti h0 h h1
  unfold sec2; gcongr
theorem sin_nn {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ Real.pi / 6) : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
theorem slp_mono {u v : ℝ} (h0 : 0 ≤ u) (h : u ≤ v) (h1 : v ≤ Real.pi / 6) : bin_slp u ≤ bin_slp v := by
  have := cos_pos6 (h0.trans h) h1; have := cos_anti h0 h h1; have := sin_nn (h0.trans h) h1
  have : Real.sin u ≤ Real.sin v := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) h
  unfold bin_slp; gcongr
theorem slp_nn {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ Real.pi / 6) : 0 ≤ bin_slp u := by
  have := cos_pos6 h0 h1; have := sin_nn h0 h1; unfold bin_slp; positivity
theorem sec2_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ Real.pi / 6) : sec2 u ≤ 4 / 3 := by
  have h := cos_ge h0 h1
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have : 3 / 4 ≤ Real.cos u ^ 2 := by nlinarith [Real.sqrt_nonneg 3]
  unfold sec2; rw [show (4 / 3 : ℝ) = (3 / 4)⁻¹ by norm_num]; gcongr
theorem sec2_deriv {u : ℝ} (h : 0 < Real.cos u) : HasDerivAt sec2 (bin_slp u) u := by
  have := ((Real.hasDerivAt_cos u).pow 2).inv (by simpa using h.ne')
  refine this.congr_deriv ?_
  unfold bin_slp; simp only [Pi.pow_apply]; field_simp; norm_num; ring

theorem sqp_deriv (x : ℝ) : HasDerivAt (fun x : ℝ => max x 0 ^ 2 / 2) (max x 0) x := by
  rw [hasDerivAt_iff_isLittleO]
  have : (fun y => max y 0 ^ 2 / 2 - max x 0 ^ 2 / 2 - (y - x) • max x 0) =O[nhds x] fun y => (y - x) ^ 2 := by
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (y - x)), smul_eq_mul, abs_le]
    rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy <;> simp only [max_eq_right, max_eq_left, hx, hy]
    · constructor <;> nlinarith
    · have := mul_nonneg (neg_nonneg.2 hx) hy; constructor <;> nlinarith
    · have := mul_nonneg hx (neg_nonneg.2 hy); constructor <;> nlinarith
    · constructor <;> nlinarith
  refine this.trans_isLittleO ?_
  have h := (Asymptotics.isLittleO_pow_sub_sub x (by norm_num : 1 < 2))
  simpa only [Real.norm_eq_abs, sq_abs] using h

/-- the part of the edge above the level `l` -/
def gp (l u : ℝ) : ℝ := max (sec2 u - l) 0
theorem gp_nn (l u : ℝ) : 0 ≤ gp l u := le_max_right _ _
section tri
variable {l a p q : ℝ} (h0 : 0 ≤ a) (ha : a ≤ p) (hp : p ≤ q) (h1 : q ≤ Real.pi / 6)
include h0 h1
theorem gp_cont (haq : a ≤ q) : ContinuousOn (gp l) (Set.uIcc a q) := by
  rw [Set.uIcc_of_le haq]
  exact fun u hu => ContinuousAt.continuousWithinAt (show Filter.Tendsto _ _ _ from ((sec2_deriv (cos_pos6 (h0.trans hu.1) (hu.2.trans h1))).continuousAt.sub continuousAt_const).max continuousAt_const)
theorem slp_cont (haq : a ≤ q) : ContinuousOn bin_slp (Set.uIcc a q) := by
  rw [Set.uIcc_of_le haq]
  intro u hu
  have := cos_pos6 (h0.trans hu.1) (hu.2.trans h1)
  unfold bin_slp
  exact ((continuous_const.mul Real.continuous_sin).continuousAt.div (Real.continuous_cos.pow 3).continuousAt (by simpa using this.ne')).continuousWithinAt
theorem gp_slp (haq : a ≤ q) : ∫ u in a..q, gp l u * bin_slp u = gp l q ^ 2 / 2 - gp l a ^ 2 / 2 := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => gp l u ^ 2 / 2) (fun u hu => ?_) ((gp_cont h0 h1 haq).mul (slp_cont h0 h1 haq)).intervalIntegrable
  rw [Set.uIcc_of_le haq] at hu
  exact (sqp_deriv (sec2 u - l)).comp u ((sec2_deriv (cos_pos6 (h0.trans hu.1) (hu.2.trans h1))).sub_const l)
include ha hp
/-- **The triangle above the level `l`** between the directions `p` and `q`; before `p` the edge is below the level: from above -/
theorem tri_zero (hl : a = p ∨ sec2 p ≤ l) : ∫ u in a..q, gp l u = ∫ u in p..q, gp l u := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := p) (gp_cont h0 (hp.trans h1) ha).intervalIntegrable (gp_cont (h0.trans ha) h1 hp).intervalIntegrable]
  rcases hl with rfl | hl
  · simp
  · rw [intervalIntegral.integral_congr (g := fun _ => 0) fun u hu => by
      rw [Set.uIcc_of_le ha] at hu
      exact max_eq_right (by linarith [sec2_mono (h0.trans hu.1) hu.2 (hp.trans h1)])]
    simp
theorem tri_up (hl : a = p ∨ sec2 p ≤ l) {K : ℝ} (hK : 0 < K) (hs : K ≤ bin_slp p) : ∫ u in a..q, gp l u ≤ (gp l q ^ 2 - gp l p ^ 2) / (2 * K) := by
  have h0' := h0.trans ha
  rw [tri_zero h0 ha hp h1 hl]
  have : ∫ u in p..q, gp l u ≤ ∫ u in p..q, K⁻¹ * (gp l u * bin_slp u) := by
    refine intervalIntegral.integral_mono_on hp (gp_cont h0' h1 hp).intervalIntegrable (((gp_cont h0' h1 hp).mul (slp_cont h0' h1 hp)).const_smul K⁻¹).intervalIntegrable fun u hu => ?_
    have := hs.trans (slp_mono h0' hu.1 (hu.2.trans h1))
    calc gp l u = K⁻¹ * (gp l u * K) := by field_simp
      _ ≤ _ := by have := gp_nn l u; gcongr
  refine this.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul, gp_slp h0' h1 hp]
  field_simp
/-- a rectangle -/
theorem tri_rect (hl : a = p ∨ sec2 p ≤ l) : ∫ u in a..q, gp l u ≤ gp l q * (q - p) := by
  rw [tri_zero h0 ha hp h1 hl]
  refine (intervalIntegral.integral_mono_on hp (gp_cont (h0.trans ha) h1 hp).intervalIntegrable intervalIntegrable_const (g := fun _ => gp l q) fun u hu =>
    max_le_max (by linarith [sec2_mono (h0.trans (ha.trans hu.1)) hu.2 h1]) le_rfl).trans ?_
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
omit ha hp in
/-- from below -/
theorem tri_lo (haq : a ≤ q) {K : ℝ} (hK : 0 < K) (hs : bin_slp q ≤ K) : (gp l q ^ 2 - gp l a ^ 2) / (2 * K) ≤ ∫ u in a..q, gp l u := by
  have : ∫ u in a..q, K⁻¹ * (gp l u * bin_slp u) ≤ ∫ u in a..q, gp l u := by
    refine intervalIntegral.integral_mono_on haq (((gp_cont h0 h1 haq).mul (slp_cont h0 h1 haq)).const_smul K⁻¹).intervalIntegrable (gp_cont h0 h1 haq).intervalIntegrable fun u hu => ?_
    have := (slp_mono (h0.trans hu.1) hu.2 h1).trans hs
    calc K⁻¹ * (gp l u * bin_slp u) ≤ K⁻¹ * (gp l u * K) := by have := gp_nn l u; gcongr
      _ = gp l u := by field_simp
  refine le_trans (le_of_eq ?_) this
  rw [intervalIntegral.integral_const_mul, gp_slp h0 h1 haq]
  field_simp
end tri

/-! ### Bins -/
theorem Bin_fin (u₀ u₁ lo hi : ℝ) : volume (Bin u₀ u₁ lo hi) ≠ ⊤ := PartA2.ne_top_of_subset fun _ h => h.1
theorem mem_Bin {u₀ u₁ lo hi : ℝ} (h0 : 0 ≤ u₀) (h1 : u₁ ≤ Real.pi / 6) (hlo : 0 < lo) {y : PQ} :
    y ∈ Bin u₀ u₁ lo hi ↔ y ∈ Hex ∧ lo ≤ nsq y ∧ nsq y < hi ∧ 0 < y.1 ∧ SectorAux.dir y ∈ Set.Ico u₀ u₁ := by
  unfold Bin
  rw [Set.mem_ofPred_eq]
  refine and_congr_right fun _ => and_congr_right fun h => and_congr_right fun _ => SectorAux.direction_iff h0 h1 (hlo.trans_le h)
theorem Bin_self (u lo hi : ℝ) : Bin u u lo hi = ∅ := by
  ext y; simp [Bin]
theorem int_on {F : PQ → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ y, |F y| ≤ C) {S : Set PQ} (hS : volume S ≠ ⊤) : IntegrableOn F S :=
  Measure.integrableOn_of_bounded hS hF.aestronglyMeasurable (Filter.Eventually.of_forall hC)
section bins
variable {p q r lo hi : ℝ} (h0 : 0 ≤ p) (hpq : p ≤ q) (hlo : 0 < lo) {F : PQ → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ y, |F y| ≤ C)
include h0 hpq hlo hF hC
/-- cut at a direction -/
theorem Bin_dir (hqr : q ≤ r) (h1 : r ≤ Real.pi / 6) : ∫ y in Bin p r lo hi, F y = (∫ y in Bin p q lo hi, F y) + ∫ y in Bin q r lo hi, F y := by
  rw [← setIntegral_union ?_ (measurableSet_Bin _ _ _ _ (h0.trans hpq) h1) (int_on hF hC (Bin_fin _ _ _ _)) (int_on hF hC (Bin_fin _ _ _ _))]
  · congr 2; ext y
    rw [Set.mem_union, mem_Bin h0 h1 hlo, mem_Bin h0 (hqr.trans h1) hlo, mem_Bin (h0.trans hpq) h1 hlo]
    simp only [Set.mem_Ico]
    constructor
    · rintro ⟨a, b, c, d, e, f⟩
      rcases lt_or_ge (SectorAux.dir y) q with h | h
      · exact .inl ⟨a, b, c, d, e, h⟩
      · exact .inr ⟨a, b, c, d, h, f⟩
    · rintro (⟨a, b, c, d, e, f⟩ | ⟨a, b, c, d, e, f⟩)
      · exact ⟨a, b, c, d, e, f.trans_le hqr⟩
      · exact ⟨a, b, c, d, hpq.trans e, f⟩
  · rw [Set.disjoint_left]
    intro y hy hy'
    rw [mem_Bin h0 (hqr.trans h1) hlo] at hy; rw [mem_Bin (h0.trans hpq) h1 hlo] at hy'
    exact absurd hy.2.2.2.2.2 (not_lt.2 hy'.2.2.2.2.1)
omit hpq in
/-- cut at a level -/
theorem Bin_lev (h1 : q ≤ Real.pi / 6) (hlh : lo ≤ hi) {hi' : ℝ} (hh : hi ≤ hi') :
    ∫ y in Bin p q lo hi', F y = (∫ y in Bin p q lo hi, F y) + ∫ y in Bin p q hi hi', F y := by
  rw [← setIntegral_union ?_ (measurableSet_Bin _ _ _ _ h0 h1) (int_on hF hC (Bin_fin _ _ _ _)) (int_on hF hC (Bin_fin _ _ _ _))]
  · congr 2; ext y
    rw [Set.mem_union, mem_Bin h0 h1 hlo, mem_Bin h0 h1 hlo, mem_Bin h0 h1 (hlo.trans_le hlh)]
    constructor
    · rintro ⟨a, b, c, d⟩
      rcases lt_or_ge (nsq y) hi with h | h
      · exact .inl ⟨a, b, h, d⟩
      · exact .inr ⟨a, h, c, d⟩
    · rintro (⟨a, b, c, d⟩ | ⟨a, b, c, d⟩)
      · exact ⟨a, b, c.trans_le hh, d⟩
      · exact ⟨a, hlh.trans b, c, d⟩
  · rw [Set.disjoint_left]
    intro y hy hy'
    exact absurd hy.2.2.1 (not_lt.2 hy'.2.1)
end bins
/-- the area of a bin -/
theorem Bin_area {p q lo hi : ℝ} (h0 : 0 ≤ p) (hpq : p ≤ q) (h1 : q ≤ Real.pi / 6) (hlo : 0 < lo) (hlh : lo ≤ hi) :
    √3 * volume.real (Bin p q lo hi) = (∫ u in p..q, wid lo hi u) / 2 := by
  have := integral_Bin h0 hpq h1 hlo hlh (fun _ => 1) measurable_const (C := 1) (by simp)
  simp only [setIntegral_const, smul_eq_mul, mul_one, intervalIntegral.integral_const] at this
  rw [this]
  have : (0 : ℝ) < √3 := by positivity
  unfold wid
  field_simp
theorem wid_int {p q lo hi : ℝ} : IntervalIntegrable (wid lo hi) volume p q := by
  refine (intervalIntegrable_const (c := |hi - lo|)).mono_fun (measurable_wid lo hi).aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
  beta_reduce; rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs, abs_of_nonneg (wid_nonneg _ _ _)]
  unfold wid
  rcases max_cases lo (min hi (Real.cos u ^ 2)⁻¹) with h | h
  · rw [h.1, sub_self]; positivity
  · rw [h.1]; exact (sub_le_sub_right (min_le_left _ _) _).trans (le_abs_self _)
theorem wid_le_gp (lo hi u : ℝ) : wid lo hi u ≤ gp lo u := by
  unfold wid gp sec2
  rcases max_cases lo (min hi (Real.cos u ^ 2)⁻¹) with h | h
  · rw [h.1, sub_self]; exact le_max_right _ _
  · rw [h.1]; exact (sub_le_sub_right (min_le_right _ _) _).trans (le_max_left _ _)
theorem wid_eq_gp {lo hi u : ℝ} (h : sec2 u ≤ hi) : wid lo hi u = gp lo u := by
  unfold wid gp; unfold sec2 at *
  rw [min_eq_right h, ← max_sub_sub_right, sub_self, max_comm]
/-- the area of a triangle -/
theorem area_le {a p q lo hi : ℝ} (h0 : 0 ≤ a) (ha : a ≤ p) (hp : p ≤ q) (h1 : q ≤ Real.pi / 6) (hlo : 0 < lo) (hlh : lo ≤ hi) (hl : a = p ∨ sec2 p ≤ lo) :
    (∀ K, 0 < K → K ≤ bin_slp p → √3 * volume.real (Bin a q lo hi) ≤ (gp lo q ^ 2 - gp lo p ^ 2) / (4 * K)) ∧ √3 * volume.real (Bin a q lo hi) ≤ gp lo q * (q - p) / 2 := by
  have haq := ha.trans hp
  have h : ∫ u in a..q, wid lo hi u ≤ ∫ u in a..q, gp lo u :=
    intervalIntegral.integral_mono_on haq wid_int (gp_cont h0 h1 haq).intervalIntegrable fun u _ => wid_le_gp _ _ _
  rw [Bin_area h0 haq h1 hlo hlh]
  refine ⟨fun K hK hs => ?_, by linarith [tri_rect h0 ha hp h1 hl]⟩
  have := tri_up h0 ha hp h1 hl hK hs
  rw [show (gp lo q ^ 2 - gp lo p ^ 2) / (4 * K) = (gp lo q ^ 2 - gp lo p ^ 2) / (2 * K) / 2 by field_simp; norm_num]; linarith
theorem area_ge {a p q lo hi : ℝ} (h0 : 0 ≤ a) (ha : a ≤ p) (hp : p ≤ q) (h1 : q ≤ Real.pi / 6) (hlo : 0 < lo) (hlh : lo ≤ hi) (hh : sec2 q ≤ hi) {K : ℝ} (hK : 0 < K)
    (hs : bin_slp q ≤ K) : (gp lo q ^ 2 - gp lo p ^ 2) / (4 * K) ≤ √3 * volume.real (Bin a q lo hi) := by
  have h : ∫ u in p..q, wid lo hi u ≤ ∫ u in a..q, wid lo hi u := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (a := a) (b := p) (c := q) wid_int wid_int]
    linarith [intervalIntegral.integral_nonneg (μ := volume) ha fun u _ => wid_nonneg lo hi u]
  rw [Bin_area h0 (ha.trans hp) h1 hlo hlh]
  rw [intervalIntegral.integral_congr (g := gp lo) fun u hu => by
    rw [Set.uIcc_of_le hp] at hu; exact wid_eq_gp ((sec2_mono ((h0.trans ha).trans hu.1) hu.2 h1).trans hh)] at h
  have := tri_lo (l := lo) (h0.trans ha) h1 hp hK hs
  rw [show (gp lo q ^ 2 - gp lo p ^ 2) / (4 * K) = (gp lo q ^ 2 - gp lo p ^ 2) / (2 * K) / 2 by field_simp; norm_num]; linarith
end SigmaFifteen.Num
