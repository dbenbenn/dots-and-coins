import Solutions.Sigma15.Density
import Solutions.Sigma15.NumSpec2
/-!
# The law and the area of a piece cut by the hexagon; the region of a partner on the unit circle
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open MeasureTheory SigmaFourteen Rule Arcs

/-- `∫ (1 / cos² - L)` -/
def FF (L u : ℝ) : ℝ := Real.tan u - L * u
theorem inv_cos_sq {u : ℝ} (h : 0 < Real.cos u) : (Real.cos u ^ 2)⁻¹ = 1 + Real.tan u ^ 2 := by
  rw [Real.tan_eq_sin_div_cos, div_pow, inv_eq_one_div, div_eq_iff (by positivity), add_mul, div_mul_cancel₀ _ (by positivity), one_mul, Real.cos_sq_add_sin_sq]
theorem FF_deriv (L : ℝ) {u : ℝ} (h : 0 < Real.cos u) : HasDerivAt (FF L) ((Real.cos u ^ 2)⁻¹ - L) u :=
  ((Real.hasDerivAt_tan h.ne').sub ((hasDerivAt_id u).const_mul L)).congr_deriv (by simp)

/-- change of variables on `[-1, 1]` -/
theorem subst_one {h g : ℝ → ℝ} (hd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt h (g x) x) (hg : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < g x) (h0 : h (-1) = -1) (h1 : h 1 = 1)
    (G : ℝ → ℝ) : ∫ x in (-1 : ℝ)..1, g x * G (h x) = ∫ x in (-1 : ℝ)..1, G x := by
  have hc : ContinuousOn h (Set.Icc (-1) 1) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have mono : StrictMonoOn h (Set.Icc (-1) 1) := strictMonoOn_of_deriv_pos (convex_Icc _ _) hc fun x hx => by
    rw [interior_Icc] at hx; rw [(hd x (Set.Ioo_subset_Icc_self hx)).deriv]; exact hg x (Set.Ioo_subset_Icc_self hx)
  have im : h '' Set.Icc (-1) 1 = Set.Icc (-1) 1 := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      have a := mono.monotoneOn (Set.left_mem_Icc.2 (by norm_num)) hx hx.1
      have b := mono.monotoneOn hx (Set.right_mem_Icc.2 (by norm_num)) hx.2
      rw [h0] at a; rw [h1] at b; exact ⟨a, b⟩
    · have := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hc
      rwa [h0, h1] at this
  have := integral_image_eq_integral_abs_deriv_smul (measurableSet_Icc (a := (-1 : ℝ)) (b := 1)) (fun x hx => (hd x hx).hasDerivWithinAt) mono.injOn G
  rw [im] at this
  rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc, this]
  refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
  rw [abs_of_pos (hg x hx), smul_eq_mul]

theorem null_line : volume {y : PQ | y.1 = 1} = 0 := by
  have : {y : PQ | y.1 = 1} = ({1} : Set ℝ) ×ˢ Set.univ := by ext y; simp
  rw [this, Measure.volume_eq_prod, Measure.prod_prod]; simp

/-- **A piece cut by the hexagon**: area and uniform coordinates. -/
theorem edge_law {L u₀ u₁ : ℝ} (h0 : 0 ≤ u₀) (h01 : u₀ < u₁) (h1 : u₁ ≤ Real.pi / 6) (hL : 1 ≤ L) (hw : L < (Real.cos u₀ ^ 2)⁻¹) :
    Region (Bin u₀ u₁ L (4 / 3)) ∧ 2 * √3 * volume.real (Bin u₀ u₁ L (4 / 3)) = FF L u₁ - FF L u₀ ∧
    ∃ φ : PQ → ℝ × ℝ, MeasurePreserving φ (nu (Bin u₀ u₁ L (4 / 3))) U ∧
      ∀ y ∈ Bin u₀ u₁ L (4 / 3), |(φ y).1| ≤ 1 ∧ |(φ y).2| ≤ 1 ∧ 0 < y.1 ∧ SectorAux.dir y ∈ Set.Ico u₀ u₁ ∧
        2 * FF L (SectorAux.dir y) = FF L u₀ + FF L u₁ + (FF L u₁ - FF L u₀) * (φ y).1 ∧
        2 * nsq y = L * (1 - (φ y).2) + (1 + Real.tan (SectorAux.dir y) ^ 2) * (1 + (φ y).2) := by
  have hp := Real.pi_pos
  have cpos : ∀ u, u₀ ≤ u → u ≤ u₁ → 0 < Real.cos u := fun u a b => Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have wpos : ∀ u, u₀ ≤ u → u ≤ u₁ → L < (Real.cos u ^ 2)⁻¹ := fun u a b => hw.trans_le (by
    have := Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) a
    exact inv_anti₀ (pow_pos (cpos u a b) 2) (pow_le_pow_left₀ (cpos u a b).le this 2))
  have wle : ∀ u, u₀ ≤ u → u ≤ u₁ → (Real.cos u ^ 2)⁻¹ ≤ 4 / 3 := fun u a b => by
    have := Real.cos_le_cos_of_nonneg_of_le_pi (h0.trans a) (by linarith) (b.trans h1)
    rw [Real.cos_pi_div_six] at this
    have t := pow_le_pow_left₀ (by positivity) this 2
    rw [div_pow, Real.sq_sqrt (by norm_num)] at t
    rw [inv_le_comm₀ (pow_pos (cpos u a b) 2) (by norm_num)]; linarith
  have full : ∀ u, u₀ ≤ u → u ≤ u₁ → wid L (4 / 3) u = (Real.cos u ^ 2)⁻¹ - L := fun u a b => by
    rw [wid, min_eq_right (wle u a b), max_eq_right (wpos u a b).le]
  have hL2 : L < 4 / 3 := (wpos u₀ le_rfl h01.le).trans_le (wle u₀ le_rfl h01.le)
  obtain ⟨c, hc⟩ : ∃ c, c = (u₀ + u₁) / 2 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = (u₁ - u₀) / 2 := ⟨_, rfl⟩
  have a0 : 0 < a := by rw [ha]; linarith
  have e0 : c - a = u₀ := by rw [hc, ha]; ring
  have e1 : c + a = u₁ := by rw [hc, ha]; ring
  have inU : ∀ x : ℝ, |x| ≤ 1 → u₀ ≤ c + a * x ∧ c + a * x ≤ u₁ := fun x hx => by
    have := abs_le.1 hx; constructor <;> nlinarith
  obtain ⟨W, hW⟩ : ∃ W, W = ∫ z, wid L (4 / 3) (c + a * z.1) ∂U := ⟨_, rfl⟩
  have W1 : W = (FF L u₁ - FF L u₀) / (2 * a) := by
    have := Model.mean_wid_tan (κ := 0) (c := c) a0 hL2.le (by linarith) (by linarith) (fun x hx => by
      have i := inU x hx; constructor <;> linarith [wpos _ i.1 i.2, wle _ i.1 i.2]) le_rfl
    rw [← hW, e0, e1] at this
    have := sub_eq_zero.1 (abs_nonpos_iff.1 this)
    rw [this, FF, FF, eq_div_iff (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity), ha]; ring
  have D0 : 0 < FF L u₁ - FF L u₀ := by
    have : StrictMonoOn (FF L) (Set.Icc u₀ u₁) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x hx => (FF_deriv L (cpos x hx.1 hx.2)).continuousAt.continuousWithinAt) fun x hx => by
        rw [interior_Icc] at hx; rw [(FF_deriv L (cpos x hx.1.le hx.2.le)).deriv]; linarith [wpos x hx.1.le hx.2.le]
    linarith [this (Set.left_mem_Icc.2 h01.le) (Set.right_mem_Icc.2 h01.le) h01]
  have W0 : 0 < W := by rw [W1]; positivity
  obtain ⟨vol, D, law⟩ := box_law (c := c) (a := a) (d := 1 / 2) (e := 1 / 2) (hi := 4 / 3) (k := 0) (et := (4 / 3 - L) / W + 1) a0 (by norm_num) (by linarith) (by linarith) (by linarith) hL2.le
    (by norm_num) (by norm_num) hW W0 (fun x _ => by
      have n1 := div_nonneg (wid_nonneg L (4 / 3) (c + a * x)) W0.le
      have n2 := div_le_div_of_nonneg_right (wid_le hL2.le (c + a * x)) W0.le
      rw [abs_le]; constructor <;> linarith)
  rw [e0, e1] at vol law
  have mem : ∀ y ∈ Bin u₀ u₁ L (4 / 3), 0 < y.1 ∧ SectorAux.dir y ∈ Set.Ico u₀ u₁ ∧ nsq y ≤ (Real.cos (SectorAux.dir y) ^ 2)⁻¹ ∧ (nsq y = (Real.cos (SectorAux.dir y) ^ 2)⁻¹ → y.1 = 1) := fun y hy => by
    obtain ⟨hx, l1, l2, l3⟩ := hy
    have hd := (SectorAux.direction_iff h0 h1 (by linarith)).1 l3
    have c0 := cpos _ hd.2.1 hd.2.2.le
    have k : y.1 = √(nsq y) * Real.cos (SectorAux.dir y) := congrArg Prod.fst (SectorAux.circ_dir hd.1)
    have k2 : y.1 ^ 2 = nsq y * Real.cos (SectorAux.dir y) ^ 2 := by
      have := congrArg (· ^ 2) k; beta_reduce at this; rwa [mul_pow, Real.sq_sqrt (by linarith)] at this
    refine ⟨hd.1, hd.2, ?_, fun h => ?_⟩
    · rw [← one_div, le_div_iff₀ (by positivity), ← k2]; exact pow_le_one₀ hd.1.le (SectorAux.fst_le_of_Hex hx)
    · rw [h, inv_mul_cancel₀ (by positivity)] at k2
      nlinarith [hd.1]
  have hR : MeasurableSet (Bin u₀ u₁ L (4 / 3)) := measurableSet_Bin _ _ _ _ h0 h1
  obtain ⟨R, hRdef⟩ : ∃ R, R = Bin u₀ u₁ L (4 / 3) := ⟨_, rfl⟩
  have ae : Rule.Box L (4 / 3) u₀ u₁ (1 / 2 - 1 / 2) (1 / 2 + 1 / 2) =ᵐ[volume] R := by
    have nl : ∀ᵐ y : PQ, ¬ y.1 = 1 := by rw [ae_iff]; simpa using null_line
    filter_upwards [nl] with y hy
    refine propext ⟨fun h => hRdef ▸ h.1, fun h => ?_⟩
    have h : y ∈ Bin u₀ u₁ L (4 / 3) := hRdef ▸ h
    obtain ⟨m1, m2, m3, m4⟩ := mem y h
    refine ⟨h, ?_⟩
    rw [Set.mem_ofPred_eq, full _ m2.1 m2.2.le]
    have := lt_of_le_of_ne m3 fun h => hy (m4 h)
    constructor <;> linarith [h.2.1]
  rw [measureReal_congr ae] at vol
  have nuE : nu (Rule.Box L (4 / 3) u₀ u₁ (1 / 2 - 1 / 2) (1 / 2 + 1 / 2)) = nu R := by
    rw [nu, nu, ProbabilityTheory.cond, ProbabilityTheory.cond, measure_congr ae, Measure.restrict_congr_set ae]
  rw [nuE] at law
  rw [← hRdef]
  have h3 : (0 : ℝ) < √3 := by positivity
  have reg : Region R := ⟨hRdef ▸ hR, fun y h => (hRdef ▸ h : y ∈ Bin u₀ u₁ L (4 / 3)).1, fun y h => hL.trans (hRdef ▸ h : y ∈ Bin u₀ u₁ L (4 / 3)).2.1,
    fun y h => (hRdef ▸ h : y ∈ Bin u₀ u₁ L (4 / 3)).2.2.1, fun h => by
      have : volume.real R = 0 := by rw [measureReal_def, h]; rfl
      rw [this] at vol
      have : 0 < 2 * a * (1 / 2) / √3 * W := by positivity
      linarith⟩
  have := reg.isProbabilityMeasure
  refine ⟨reg, by rw [vol, W1]; field_simp, ?_⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ → ℝ, X = fun u => (2 * FF L u - FF L u₀ - FF L u₁) / (FF L u₁ - FF L u₀) := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : PQ → ℝ × ℝ, φ = fun y => (X (SectorAux.dir y), 2 * (nsq y - L) / ((Real.cos (SectorAux.dir y) ^ 2)⁻¹ - L) - 1) := ⟨_, rfl⟩
  have mT : Measurable Real.tan := by
    rw [show Real.tan = fun u => Real.sin u / Real.cos u from funext Real.tan_eq_sin_div_cos]; exact Real.measurable_sin.div Real.measurable_cos
  have mX : Measurable X := by
    rw [hX]; unfold FF
    exact ((((mT.sub (measurable_id.const_mul L)).const_mul 2).sub_const _).sub_const _).div_const _
  have mm : Measurable φ := by
    rw [hφ]
    exact (mX.comp SectorAux.measurable_dir).prodMk ((((PartA2.measurable_nsq.sub_const L).const_mul 2).div
      (((Real.measurable_cos.comp SectorAux.measurable_dir).pow_const 2).inv.sub_const L)).sub_const 1)
  refine ⟨φ, ⟨mm, ?_⟩, fun y hy => ?_⟩
  · ext S hS
    rw [Measure.map_apply mm hS]
    refine (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
    have l := law ((φ ⁻¹' S).indicator fun _ => 1) (measurable_const.indicator (mm hS)) 1 fun y => by
      by_cases h : y ∈ φ ⁻¹' S
      · rw [Set.indicator_of_mem h]; simp
      · rw [Set.indicator_of_notMem h]; simp
    rw [integral_indicator_const _ (mm hS), smul_eq_mul, mul_one, D.integral] at l
    obtain ⟨I, hI⟩ : ∃ I : ℝ × ℝ → ℝ, I = S.indicator fun _ => 1 := ⟨_, rfl⟩
    have mI : Measurable I := by rw [hI]; exact measurable_const.indicator hS
    have bI : ∀ z, |I z| ≤ 1 := fun z => by
      rw [hI]
      by_cases h : z ∈ S
      · rw [Set.indicator_of_mem h]; simp
      · rw [Set.indicator_of_notMem h]; simp
    have key : ∀ᵐ z ∂U, wid L (4 / 3) (c + a * z.1) / W * (φ ⁻¹' S).indicator (fun _ => 1) (Rule.pt L (4 / 3) (c + a * z.1) (1 / 2 + 1 / 2 * z.2)) =
        wid L (4 / 3) (c + a * z.1) / W * I (X (c + a * z.1), z.2) := by
      filter_upwards [ae_U] with z hz
      obtain ⟨i0, i1⟩ := inU z.1 hz.1
      have wd := full _ i0 i1
      have wp := wpos _ i0 i1
      have z2 := abs_le.1 hz.2
      have s0 : 0 < L + ((Real.cos (c + a * z.1) ^ 2)⁻¹ - L) * (1 / 2 + 1 / 2 * z.2) := by nlinarith
      have pp : φ (Rule.pt L (4 / 3) (c + a * z.1) (1 / 2 + 1 / 2 * z.2)) = (X (c + a * z.1), z.2) := by
        rw [hφ]
        beta_reduce
        rw [Rule.pt, wd, (SectorAux.dir_circ (Real.sqrt_pos.2 s0) (by linarith) (by linarith)).2, SectorAux.nsq_circ, Real.sq_sqrt s0.le]
        refine Prod.ext rfl ?_
        change _ = z.2
        rw [sub_eq_iff_eq_add, div_eq_iff (by linarith)]; ring
      congr 1
      rw [hI]
      by_cases h : (X (c + a * z.1), z.2) ∈ S
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (by rw [Set.mem_preimage, pp]; exact h)]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (by rw [Set.mem_preimage, pp]; exact h)]
    rw [l, integral_congr_ae key]
    have mw : Measurable fun x : ℝ => wid L (4 / 3) (c + a * x) := (measurable_wid L (4 / 3)).comp (by fun_prop)
    have i1 : Integrable (fun z : ℝ × ℝ => wid L (4 / 3) (c + a * z.1) / W * I (X (c + a * z.1), z.2)) U :=
      intU (C := (4 / 3 - L) / W) (((mw.comp measurable_fst).div_const W).mul (mI.comp ((mX.comp (by fun_prop)).prodMk measurable_snd))) fun z _ _ => by
        rw [abs_mul, abs_of_nonneg (div_nonneg (wid_nonneg _ _ _) W0.le)]
        exact (mul_le_of_le_one_right (div_nonneg (wid_nonneg _ _ _) W0.le) (bI _)).trans (div_le_div_of_nonneg_right (wid_le hL2.le _) W0.le)
    have i2 : Integrable I U := intU (C := 1) mI fun z _ _ => bI z
    have e2 : U.real S = ∫ z, I z ∂U := by rw [hI, integral_indicator_const _ hS, smul_eq_mul, mul_one]
    rw [e2, integral_U i1, integral_U i2]
    congr 1
    simp only [intervalIntegral.integral_const_mul]
    have s := subst_one (h := fun x => X (c + a * x)) (g := fun x => ((Real.cos (c + a * x) ^ 2)⁻¹ - L) / W) (fun x hx => by
        obtain ⟨i0, i1⟩ := inU x (abs_le.2 hx)
        have l : HasDerivAt (fun x : ℝ => c + a * x) a x := (((hasDerivAt_id x).const_mul a).const_add c).congr_deriv (by ring)
        have t := (((((FF_deriv L (cpos _ i0 i1)).comp x l).const_mul 2).sub_const (FF L u₀)).sub_const (FF L u₁)).div_const (FF L u₁ - FF L u₀)
        rw [hX]
        refine t.congr_deriv ?_
        rw [W1]; field_simp)
      (fun x hx => by
        obtain ⟨i0, i1⟩ := inU x (abs_le.2 hx)
        exact div_pos (by linarith [wpos _ i0 i1]) W0)
      (by rw [hX]; beta_reduce; rw [show c + a * -1 = u₀ by rw [← e0]; ring, div_eq_iff D0.ne']; ring)
      (by rw [hX]; beta_reduce; rw [show c + a * 1 = u₁ by rw [← e1]; ring, div_eq_iff D0.ne']; ring) fun x => ∫ y in (-1 : ℝ)..1, I (x, y)
    rw [← s]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    obtain ⟨i0, i1⟩ := inU x (abs_le.2 hx)
    rw [full _ i0 i1]
  · have hy : y ∈ Bin u₀ u₁ L (4 / 3) := hRdef ▸ hy
    obtain ⟨m1, m2, m3, -⟩ := mem y hy
    have wp := wpos _ m2.1 m2.2.le
    have m : MonotoneOn (FF L) (Set.Icc u₀ u₁) := monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (FF_deriv L (cpos x hx.1 hx.2)).continuousAt.continuousWithinAt)
      (fun x hx => by rw [interior_Icc] at hx; exact (FF_deriv L (cpos x hx.1.le hx.2.le)).differentiableAt.differentiableWithinAt) fun x hx => by
        rw [interior_Icc] at hx; rw [(FF_deriv L (cpos x hx.1.le hx.2.le)).deriv]; linarith [wpos x hx.1.le hx.2.le]
    have k0 := m (Set.left_mem_Icc.2 h01.le) (Set.Ico_subset_Icc_self m2) m2.1
    have k1 := m (Set.Ico_subset_Icc_self m2) (Set.right_mem_Icc.2 h01.le) m2.2.le
    have l1 := hy.2.1
    rw [hφ, hX]
    beta_reduce
    refine ⟨?_, ?_, m1, m2, ?_, ?_⟩
    · rw [abs_le, le_div_iff₀ D0, div_le_iff₀ D0]; constructor <;> linarith
    · rw [abs_le]
      have q0 : 0 ≤ 2 * (nsq y - L) / ((Real.cos (SectorAux.dir y) ^ 2)⁻¹ - L) := div_nonneg (by linarith) (by linarith)
      have q1 : 2 * (nsq y - L) / ((Real.cos (SectorAux.dir y) ^ 2)⁻¹ - L) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      constructor <;> linarith
    · rw [mul_div_cancel₀ _ D0.ne']; ring
    · rw [← inv_cos_sq (cpos _ m2.1 m2.2.le)]
      obtain ⟨w, hw⟩ : ∃ w, w = (Real.cos (SectorAux.dir y) ^ 2)⁻¹ - L := ⟨_, rfl⟩
      have w0 : w ≠ 0 := by rw [hw]; linarith
      rw [← hw, show (Real.cos (SectorAux.dir y) ^ 2)⁻¹ = w + L by rw [hw]; ring]
      field_simp; ring
end SigmaFifteen.Num
