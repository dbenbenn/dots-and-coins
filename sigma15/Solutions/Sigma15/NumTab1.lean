import Solutions.Sigma15.NumSpec
import Solutions.Sigma15.Boxes
import Solutions.Sigma15.Density
/-!
# The law of a full region: uniform in direction and squared distance
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open MeasureTheory SigmaFourteen Rule Arcs

/-- a full region is a box with the constant width `hi - lo` -/
theorem full_wid {G : Reg} (hG : G.OK) {u : ℝ} (h0 : G.u₀ ≤ u) (h1 : u ≤ G.u₁) : G.hi ≤ (Real.cos u ^ 2)⁻¹ := by
  have hp := Real.pi_pos
  have c0 : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [hG.h0], by linarith [hG.h1]⟩
  have c1 : Real.cos u ≤ Real.cos G.u₀ := Real.cos_le_cos_of_nonneg_of_le_pi hG.h0 (by linarith [hG.h1]) h0
  have c2 := pow_le_pow_left₀ c0.le c1 2
  have hh : 0 ≤ G.hi := by linarith [hG.lo, hG.lohi]
  rw [← one_div, le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left c2 hh).trans hG.full

/-- **Coordinates of a full region**: uniform on the square. -/
theorem reg_law {G : Reg} (hG : G.OK) : Region G.R ∧ ∃ φ : PQ → ℝ × ℝ, MeasurePreserving φ (nu G.R) U ∧ Measurable φ ∧
    ∀ y ∈ G.R, |(φ y).1| ≤ 1 ∧ |(φ y).2| ≤ 1 ∧ y = G.pt (φ y).1 (φ y).2 := by
  have hp := Real.pi_pos
  have g0 := hG.h0; have g1 := hG.h1; have g01 := hG.h01; have glo := hG.lo; have glh := hG.lohi; have ghi := hG.hi
  obtain ⟨c, hc⟩ : ∃ c, c = (G.u₀ + G.u₁) / 2 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = (G.u₁ - G.u₀) / 2 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (G.lo + G.hi) / 2 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = (G.hi - G.lo) / 2 := ⟨_, rfl⟩
  have a0 : 0 < a := by rw [ha]; linarith
  have w0 : 0 < w := by rw [hw]; linarith
  have e0 : c - a = G.u₀ := by rw [hc, ha]; ring
  have e1 : c + a = G.u₁ := by rw [hc, ha]; ring
  have full : ∀ u, G.u₀ ≤ u → u ≤ G.u₁ → wid G.lo G.hi u = G.hi - G.lo := fun u h h' => by
    rw [wid, min_eq_left (full_wid hG h h'), max_eq_right glh.le]
  have inU : ∀ x : ℝ, |x| ≤ 1 → G.u₀ ≤ c + a * x ∧ c + a * x ≤ G.u₁ := fun x hx => by
    have := abs_le.1 hx; constructor <;> nlinarith
  obtain ⟨W, W0, D⟩ := Model.dens_full (c := c) (a := a) glh fun x hx => full_wid hG (inU x hx).1 (inU x hx).2
  have bx : Rule.Box G.lo G.hi (c - a) (c + a) (1 / 2 - 1 / 2) (1 / 2 + 1 / 2) = G.R := by
    rw [e0, e1]
    refine Set.inter_eq_left.2 fun y hy => ?_
    obtain ⟨-, h1, h2, h3⟩ := hy
    have hd := ((SectorAux.direction_iff g0 g1 (by linarith)).1 h3).2
    rw [Set.mem_ofPred_eq, full _ hd.1 hd.2.le]
    constructor <;> linarith
  obtain ⟨vol, D1, law⟩ := box_law (c := c) (a := a) (d := 1 / 2) (e := 1 / 2) a0 (by norm_num) (by linarith) (by linarith) (by linarith) glh.le (by norm_num) (by norm_num) rfl W0 D
  rw [bx] at vol law
  have hR : MeasurableSet G.R := measurableSet_Bin _ _ _ _ g0 g1
  have reg : Region G.R := ⟨hR, fun y h => h.1, fun y h => glo.trans h.2.1, fun y h => h.2.2.1.trans ghi, fun h => by
    have : volume.real G.R = 0 := by rw [measureReal_def, h]; rfl
    rw [this] at vol
    have : 0 < 2 * a * (1 / 2) / √3 * ∫ z, wid G.lo G.hi (c + a * z.1) ∂U := by positivity
    linarith⟩
  have := reg.isProbabilityMeasure
  refine ⟨reg, fun y => ((SectorAux.dir y - c) / a, (nsq y - m) / w), ?_, ?_, ?_⟩
  · have mm : Measurable fun y : PQ => ((SectorAux.dir y - c) / a, (nsq y - m) / w) :=
      ((SectorAux.measurable_dir.sub_const c).div_const a).prodMk ((PartA2.measurable_nsq.sub_const m).div_const w)
    refine ⟨mm, ?_⟩
    ext S hS
    rw [Measure.map_apply mm hS]
    refine (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
    have l := law ((fun y : PQ => ((SectorAux.dir y - c) / a, (nsq y - m) / w)) ⁻¹' S |>.indicator fun _ => 1) (measurable_const.indicator (mm hS)) 1 fun y => by
      by_cases h : y ∈ (fun y : PQ => ((SectorAux.dir y - c) / a, (nsq y - m) / w)) ⁻¹' S
      · rw [Set.indicator_of_mem h]; simp
      · rw [Set.indicator_of_notMem h]; simp
    rw [integral_indicator_const _ (mm hS), smul_eq_mul, mul_one, D1.integral] at l
    rw [l, ← mul_one (U.real S), ← smul_eq_mul (U.real S), ← integral_indicator_const (1 : ℝ) hS]
    refine integral_congr_ae ?_
    filter_upwards [ae_U] with z hz
    obtain ⟨i0, i1⟩ := inU z.1 hz.1
    have wd := full _ i0 i1
    have z2 := abs_le.1 hz.2
    have s0 : 0 < G.lo + (G.hi - G.lo) * (1 / 2 + 1 / 2 * z.2) := by nlinarith
    have pp : ((SectorAux.dir (Rule.pt G.lo G.hi (c + a * z.1) (1 / 2 + 1 / 2 * z.2)) - c) / a, (nsq (Rule.pt G.lo G.hi (c + a * z.1) (1 / 2 + 1 / 2 * z.2)) - m) / w) = z := by
      rw [Rule.pt, wd, (SectorAux.dir_circ (Real.sqrt_pos.2 s0) (by linarith) (by linarith)).2, SectorAux.nsq_circ, Real.sq_sqrt s0.le]
      refine Prod.ext ?_ ?_
      · change (c + a * z.1 - c) / a = z.1
        field_simp; ring
      · change (G.lo + (G.hi - G.lo) * (1 / 2 + 1 / 2 * z.2) - m) / w = z.2
        rw [div_eq_iff w0.ne', hm, hw]; ring
    have WW : wid G.lo G.hi (c + a * z.1) / ∫ z, wid G.lo G.hi (c + a * z.1) ∂U = 1 := by
      rw [wd, W, div_self (by linarith)]
    change _ / _ * _ = _
    rw [WW, one_mul]
    by_cases h : z ∈ S
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem]
      change (_, _) ∈ S
      rw [pp]; exact h
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem]
      change ¬ (_, _) ∈ S
      rw [pp]; exact h
  · exact ((SectorAux.measurable_dir.sub_const c).div_const a).prodMk ((PartA2.measurable_nsq.sub_const m).div_const w)
  · intro y hy
    obtain ⟨-, h1, h2, h3⟩ := hy
    have hd := (SectorAux.direction_iff g0 g1 (by linarith)).1 h3
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_le, le_div_iff₀ a0, div_le_iff₀ a0]; constructor <;> linarith [hd.2.1, hd.2.2]
    · rw [abs_le, le_div_iff₀ w0, div_le_iff₀ w0, hm, hw]; constructor <;> linarith
    · rw [Reg.pt, ← hc, ← ha, ← hm, ← hw, mul_div_cancel₀ _ w0.ne', mul_div_cancel₀ _ a0.ne', add_sub_cancel, add_sub_cancel]
      exact SectorAux.circ_dir hd.1
end SigmaFifteen.Num
