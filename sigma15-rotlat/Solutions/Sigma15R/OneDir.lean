import Solutions.Sigma15R.OneGeo
import Solutions.Sigma15R.Far
/-! # One far partner: the two functions on the torus as integrals over directions

`FF p q x` is the function with weights `p l` for `M` and `q l` for `N` in the band `l`; `Gd p q x t` its density in the direction `(1, t)` of the half sector. -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.FarR.OneB
open MeasureTheory SigmaFourteen SigmaFifteen SigmaFifteen.One Finset PartC1

/-- `2 (v, c)` for the direction `v = (1, t)` turned back by `g` -/
def aa (g : PQ → PQ) (t : ℝ) (c : PQ) : ℝ := 2 * ip (1, t) (g c)

theorem nsq_y {s t : ℝ} (s0 : 0 ≤ s) (s1 : s < 1) (t0 : 0 ≤ t) (t1 : t ≤ 1 / 3) : nsq (s, s * t) < 4 / 3 := by
  rw [nsq_ray]; have : t ^ 2 ≤ (1 / 3) ^ 2 := pow_le_pow_left₀ t0 t1 2
  have : s ^ 2 < 1 := by nlinarith
  nlinarith [sq_nonneg s, sq_nonneg t]
theorem ip_y (g : PQ → PQ) (s t : ℝ) (c : PQ) : 2 * ip (s, s * t) (g c) = s * aa g t c := by rw [ip_ray]; unfold aa; ring

theorem fN_one {g : PQ → PQ} (hg : Sym g) {x : PQ} (hx : nsq x ≤ 4 / 3) {s t : ℝ} (s0 : 0 ≤ s) (s1 : s < 1) (t0 : 0 ≤ t) (t1 : t ≤ 1 / 3)
    (h : ∀ j < 7, s * aa g t (x + off j) < nsq (x + off j)) : fN (g x) (s, s * t) = 1 := by
  unfold fN; rw [if_pos]
  unfold W; simp only [Set.mem_ofPred_eq]
  rw [hg.forall_iff x (fun z => 2 * ip (s, s * t) z < nsq z)]
  intro i j
  rcases lat7 i j with k | ⟨m, k7, k⟩
  · rw [hg.add]
    exact far_lat (by rwa [hg.nsq]) (nsq_y s0 s1 t0 t1) (by rwa [hg.nsq])
  · rw [k, hg.nsq, ip_y]; exact h m k7
theorem fN_zero {g : PQ → PQ} (hg : Sym g) {x : PQ} {s t : ℝ} (j : ℕ) (h : nsq (x + off j) ≤ s * aa g t (x + off j)) : fN (g x) (s, s * t) = 0 := by
  unfold fN; rw [if_neg]
  unfold W; simp only [Set.mem_ofPred_eq]
  rw [hg.forall_iff x (fun z => 2 * ip (s, s * t) z < nsq z)]
  intro H
  obtain ⟨a, b, e⟩ := off_lat j
  have := H a b
  rw [← e, hg.nsq, ip_y] at this; linarith
theorem sqrt_y {s : ℝ} (s0 : 0 ≤ s) (t : ℝ) : √(nsq (s, s * t)) = s * √(1 + 3 * t ^ 2) := by
  rw [nsq_ray, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq s0]
theorem fM_one {g : PQ → PQ} (hg : Sym g) {x : PQ} (hx : nsq x ≤ 4 / 3) {s t : ℝ} (s0 : 0 ≤ s)
    (h : ∀ j < 7, aa g t (x + off j) ≤ √(1 + 3 * t ^ 2) * nsq (x + off j)) : fM (g x) (s, s * t) = 1 := by
  unfold fM; rw [if_pos]
  unfold WM; simp only [Set.mem_ofPred_eq]
  rw [hg.forall_iff x (fun z => 2 * ip (s, s * t) z ≤ √(nsq (s, s * t)) * nsq z)]
  intro i j
  have rp : 0 < √(1 + 3 * t ^ 2) := Real.sqrt_pos.2 (w_pos t)
  rw [sqrt_y s0, ip_y]
  suffices H : aa g t (x + latPt i j) ≤ √(1 + 3 * t ^ 2) * nsq (g (x + latPt i j)) by nlinarith
  rcases lat7 i j with k | ⟨m, k7, k⟩
  · have := far_lat (x := g x) (y := ((√(1 + 3 * t ^ 2))⁻¹, (√(1 + 3 * t ^ 2))⁻¹ * t)) (l := g (latPt i j)) (by rwa [hg.nsq])
      (by rw [nsq_ray, inv_pow, Real.sq_sqrt (w_pos t).le, inv_mul_cancel₀ (w_pos t).ne']; norm_num) (by rwa [hg.nsq])
    rw [← hg.add, ip_y, inv_mul_eq_div, div_lt_iff₀ rp] at this
    linarith
  · rw [k, hg.nsq]; exact h m k7
theorem fM_zero {g : PQ → PQ} (hg : Sym g) {x : PQ} {s t : ℝ} (s0 : 0 < s) (j : ℕ) (h : √(1 + 3 * t ^ 2) * nsq (x + off j) < aa g t (x + off j)) : fM (g x) (s, s * t) = 0 := by
  unfold fM; rw [if_neg]
  unfold WM; simp only [Set.mem_ofPred_eq]
  rw [hg.forall_iff x (fun z => 2 * ip (s, s * t) z ≤ √(nsq (s, s * t)) * nsq z)]
  intro H
  obtain ⟨a, b, e⟩ := off_lat j
  have := H a b
  rw [← e, hg.nsq, ip_y, sqrt_y s0.le] at this
  nlinarith
theorem fN_zero_of_M {g : PQ → PQ} (hg : Sym g) {x : PQ} {s t : ℝ} (s0 : 0 < s) (hw : 1 ≤ s ^ 2 * (1 + 3 * t ^ 2)) (j : ℕ)
    (h : √(1 + 3 * t ^ 2) * nsq (x + off j) < aa g t (x + off j)) : fN (g x) (s, s * t) = 0 := by
  refine fN_zero hg j ?_
  have r1 : 1 ≤ s * √(1 + 3 * t ^ 2) := by
    rw [← Real.sqrt_sq s0.le, ← Real.sqrt_mul (sq_nonneg _)]; exact Real.one_le_sqrt.2 hw
  have n0 := nsq_nonneg' (x + off j)
  nlinarith

/-! ### The functions on the torus -/
variable (p q : ℕ → ℝ)
/-- the integrand -/
def hh (x y : PQ) : ℝ := ∑ l ∈ range 3, (Band b15 l).indicator (fun y => p l * fM x y + q l * fN x y) y
def FF (x : PQ) : ℝ := κ * ∑ l ∈ range 3, (p l * ∫ y in Band b15 l, fM x y) + κ * ∑ l ∈ range 3, (q l * ∫ y in Band b15 l, fN x y)
/-- the density in the direction `t` -/
def Gd (x : PQ) (t : ℝ) : ℝ := ∫ s in (55 / 64 : ℝ)..1, hh p q x (s, s * t) * s

theorem meas_ind2 {f : PQ → PQ → ℝ} (hf : Measurable (Function.uncurry f)) (l : ℕ) : Measurable (Function.uncurry fun x y => (Band b15 l).indicator (f x) y) := by
  have : (Function.uncurry fun x y => (Band b15 l).indicator (f x) y) = (Prod.snd ⁻¹' Band b15 l).indicator (Function.uncurry f) := by
    ext ⟨x, y⟩; rfl
  rw [this]; exact hf.indicator ((SectorAux.measurableSet_Band b15 l).preimage measurable_snd)
theorem meas_hh : Measurable (Function.uncurry (hh p q)) := by
  have : Function.uncurry (hh p q) = fun z => ∑ l ∈ range 3, Function.uncurry (fun x y => (Band b15 l).indicator (fun y => p l * fM x y + q l * fN x y) y) z := by
    ext ⟨x, y⟩; rfl
  rw [this]
  refine Finset.measurable_sum _ fun l _ => meas_ind2 ?_ l
  exact (SectorAux.measurable_fM.const_mul _).add (SectorAux.measurable_fN.const_mul _)
def bdC : ℝ := ∑ l ∈ range 3, (|p l| + |q l|)
theorem hh_le (x y : PQ) : |hh p q x y| ≤ bdC p q := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
  by_cases h : y ∈ Band b15 l
  · rw [Set.indicator_of_mem h]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (SectorAux.abs_fM_le x y)) (mul_le_of_le_one_right (abs_nonneg _) (SectorAux.abs_fN_le x y))
  · rw [Set.indicator_of_notMem h, abs_zero]; positivity

theorem int_hh (x : PQ) {R : Set PQ} (hR : volume R ≠ ⊤) : IntegrableOn (hh p q x) R :=
  Measure.integrableOn_of_bounded (M := bdC p q) hR ((meas_hh p q).comp measurable_prodMk_left).aestronglyMeasurable (.of_forall fun y => hh_le p q x y)

theorem hh_sym {g : PQ → PQ} (hg : Sym g) (x y : PQ) : hh p q (g x) (g y) = hh p q x y := by
  unfold hh; refine sum_congr rfl fun l _ => ?_
  by_cases h : y ∈ Band b15 l
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((SectorAux.Sym_mem_Band hg b15 l y).2 h), SectorAux.Sym_fM hg, SectorAux.Sym_fN hg]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun k => h ((SectorAux.Sym_mem_Band hg b15 l y).1 k))]

theorem Hex_fin : volume Hex ≠ ⊤ := PartA2.volume_Hex_ne_top
theorem FF_eq (x : PQ) : FF p q x = κ * ∫ y in Hex, hh p q x y := by
  have i : ∀ l, IntegrableOn (fun y => p l * fM x y + q l * fN x y) (Band b15 l) := fun l =>
    ((good_fM.integrableOn (Band_subset b15 l) x).const_mul _).add ((good_fN.integrableOn (Band_subset b15 l) x).const_mul _)
  have e : ∫ y in Hex, hh p q x y = ∑ l ∈ range 3, ∫ y in Band b15 l, (p l * fM x y + q l * fN x y) := by
    unfold hh
    rw [integral_finsetSum _ fun l _ => ((integrable_indicator_iff (SectorAux.measurableSet_Band b15 l)).2 (i l)).integrableOn]
    refine sum_congr rfl fun l _ => ?_
    rw [setIntegral_indicator (SectorAux.measurableSet_Band b15 l), Set.inter_eq_right.2 (Band_subset b15 l)]
  rw [e, FF, ← mul_add, ← sum_add_distrib]
  congr 1; refine sum_congr rfl fun l _ => ?_
  rw [integral_add ((good_fM.integrableOn (Band_subset b15 l) x).const_mul _) ((good_fN.integrableOn (Band_subset b15 l) x).const_mul _), integral_const_mul, integral_const_mul]

theorem sym_FF {g : PQ → PQ} (hg : Sym g) (x : PQ) : FF p q (g x) = FF p q x := by
  rw [FF_eq, FF_eq, ← integral_indicator PartA2.measurableSet_Hex, ← integral_indicator PartA2.measurableSet_Hex]
  congr 1
  rw [← hg.mp.map_eq, integral_map hg.mp.measurable.aemeasurable, hg.mp.map_eq]
  · refine integral_congr_ae (.of_forall fun y => ?_)
    beta_reduce
    by_cases h : y ∈ Hex
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hg.mem_Hex y).2 h), hh_sym p q hg]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun k => h ((hg.mem_Hex y).1 k))]
  · rw [hg.mp.map_eq]; exact ((((meas_hh p q).comp measurable_prodMk_left).indicator PartA2.measurableSet_Hex)).aestronglyMeasurable
theorem WM_add_lat (x : PQ) (i j : ℤ) : WM (x + latPt i j) = WM x := by
  ext y; exact forall_add_lat x i j fun z => 2 * ip y z ≤ √(nsq y) * nsq z
theorem fM_add_lat (x y : PQ) (i j : ℤ) : fM (x + latPt i j) y = fM x y := by
  classical
  unfold fM; exact if_congr (by rw [WM_add_lat]) rfl rfl
theorem fN_add_lat (x y : PQ) (i j : ℤ) : fN (x + latPt i j) y = fN x y := by
  classical
  unfold fN; exact if_congr (by rw [W_add_lat]) rfl rfl
theorem symFF : PartH.Sym (FF p q) where
  lat x i j := by
    have : hh p q (x + latPt i j) = hh p q x := by
      ext y; unfold hh; simp only [fM_add_lat, fN_add_lat]
    rw [FF_eq, FF_eq, this]
  rot x := sym_FF p q sym_rotL x
  ref x := sym_FF p q sym_refL x

/-! ### Directions -/
theorem Hs_hh {x y : PQ} (h : y ∉ Hs) (hs : y ∈ Sec) : hh p q x y = 0 := by
  unfold hh; refine sum_eq_zero fun l _ => Set.indicator_of_notMem (fun k => h ⟨k.1, hs, ?_⟩) _
  have : (1 : ℝ) ≤ b15 l := by unfold b15; have : (0 : ℝ) ≤ l := Nat.cast_nonneg l; linarith
  exact this.trans k.2.1

theorem int_Gd (x : PQ) : IntegrableOn (Function.uncurry fun s t => hh p q x (s, s * t) * s) (Set.Ioc (55 / 64 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) (1 / 3)) := by
  refine Measure.integrableOn_of_bounded (M := bdC p q) ?_ ?_ ?_
  · rw [Measure.volume_eq_prod, Measure.prod_prod]; simp [ENNReal.mul_eq_top]
  · have h : Measurable fun z : ℝ × ℝ => (z.1, z.1 * z.2) := measurable_fst.prodMk (measurable_fst.mul measurable_snd)
    exact ((((meas_hh p q).comp measurable_prodMk_left).comp h).mul measurable_fst).aestronglyMeasurable
  · rw [ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)]
    refine .of_forall fun ⟨s, t⟩ h => ?_
    have h1 := h.1.1; have h2 := h.1.2
    simp only at h1 h2
    simp only [Function.uncurry, Real.norm_eq_abs, abs_mul]
    rw [abs_of_pos (by linarith : 0 < s)]
    exact (mul_le_of_le_one_right (abs_nonneg _) h2).trans (hh_le p q x _)
theorem Gd_int (x : PQ) : IntervalIntegrable (Gd p q x) volume 0 (1 / 3) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
  have h := int_Gd p q x
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
  have := h.integral_prod_right
  refine this.congr (.of_forall fun t => ?_)
  simp only [Function.uncurry, Gd]
  rw [intervalIntegral.integral_of_le (by norm_num)]

theorem half_eq (x : PQ) : ∫ y in Hex ∩ Sec, hh p q x y = ∫ t in (0 : ℝ)..(1 / 3), Gd p q x t := by
  have e1 : ∫ y in Hex ∩ Sec, hh p q x y = ∫ y in LW (55 / 64) 1 0 (1 / 3), hh p q x y := by
    have hm : MeasurableSet (Hex ∩ Sec) := PartA2.measurableSet_Hex.inter measurableSet_Sec
    rw [← integral_indicator hm, ← integral_indicator (OneArc.measurableSet_LW _ _ _ _)]
    refine integral_congr_ae ?_
    have hH := OneArc.Hs_ae_eq
    filter_upwards [hH, OneArc.ae_fst_ne 1, SectorAux.ae_line 1 (-3) (by simp)] with y hy a1 a2
    have hy : y ∈ Hs ↔ y ∈ LW (1 - 9 / 64) 1 0 (1 / 3) ∧ 1 ≤ nsq y := by exact iff_of_eq (show (y ∈ Hs) = (y ∈ (LW (1 - 9 / 64) 1 0 (1 / 3) ∩ {y | 1 ≤ nsq y} : Set PQ)) from hy)
    rw [show (1 - 9 / 64 : ℝ) = 55 / 64 by norm_num] at hy
    by_cases k : y ∈ Hs
    · have k' : y ∈ Hex ∩ Sec := ⟨k.1, k.2.1⟩
      rw [Set.indicator_of_mem k', Set.indicator_of_mem (hy.1 k).1]
    · have z : y ∈ Sec → hh p q x y = 0 := Hs_hh p q k
      have l : (Hex ∩ Sec).indicator (hh p q x) y = 0 := by
        by_cases m : y ∈ Hex ∩ Sec
        · rw [Set.indicator_of_mem m]; exact z m.2
        · exact Set.indicator_of_notMem m _
      rw [l]
      by_cases m : y ∈ LW (55 / 64) 1 0 (1 / 3)
      · rw [Set.indicator_of_mem m]; symm; refine z ((mem_Sec y).2 ?_)
        obtain ⟨⟨m1, m2⟩, m3, m4⟩ := m
        exact ⟨by linarith, by linarith, by linarith⟩
      · rw [Set.indicator_of_notMem m]
  have hfin : volume (LW (55 / 64) 1 0 (1 / 3)) ≠ ⊤ := by
    have := OneArc.HB_ne_top; unfold OneArc.HB at this; rwa [show (1 - 9 / 64 : ℝ) = 55 / 64 by norm_num] at this
  rw [e1, OneArc.integral_LW (by norm_num) (by norm_num) (by norm_num) (int_hh p q x hfin)]
  have h := int_Gd p q x
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
  unfold Gd
  simp only [intervalIntegral.integral_of_le (show (55 / 64 : ℝ) ≤ 1 by norm_num), intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 / 3 by norm_num)]
  exact integral_integral_swap h

/-- **the function on the torus as a sum over the twelve half sectors** -/
theorem FF_dir (x : PQ) : FF p q x = κ * ∑ k ∈ range 6, ((∫ t in (0 : ℝ)..(1 / 3), Gd p q (rotL^[k] x) t) + ∫ t in (0 : ℝ)..(1 / 3), Gd p q (refL (rotL^[k] x)) t) := by
  have mf : ∀ f : PQ → PQ → ℝ, Measurable (Function.uncurry f) → ∀ x, Measurable (f x) := fun f hf x => hf.comp measurable_prodMk_left
  have key : ∀ (l : ℕ), (∫ y in Band b15 l, (p l * fM x y + q l * fN x y)) = ∑ k ∈ range 6, ((∫ y in HalfBand b15 l, (p l * fM (rotL^[k] x) y + q l * fN (rotL^[k] x) y)) +
      ∫ y in HalfBand b15 l, (p l * fM (refL (rotL^[k] x)) y + q l * fN (refL (rotL^[k] x)) y)) := fun l => by
    have m : ∀ x, Measurable fun y => p l * fM x y + q l * fN x y := fun x => ((mf fM SectorAux.measurable_fM x).const_mul _).add ((mf fN SectorAux.measurable_fN x).const_mul _)
    refine SectorAux.integral_Band_eq b15 l (C := |p l| + |q l|) (m x) (fun y => ?_) (fun k => m _) (fun k => m _) (fun k y => ?_) (fun k y => ?_)
    · refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (SectorAux.abs_fM_le x y)) (mul_le_of_le_one_right (abs_nonneg _) (SectorAux.abs_fN_le x y))
    · rw [SectorAux.Sym_fM (sym_rotL.iterate k), SectorAux.Sym_fN (sym_rotL.iterate k)]
    · rw [SectorAux.Sym_fM sym_refL, SectorAux.Sym_fN sym_refL, SectorAux.Sym_fM (sym_rotL.iterate k), SectorAux.Sym_fN (sym_rotL.iterate k)]
  have half : ∀ z : PQ, ∑ l ∈ range 3, ∫ y in HalfBand b15 l, (p l * fM z y + q l * fN z y) = ∫ t in (0 : ℝ)..(1 / 3), Gd p q z t := fun z => by
    rw [← half_eq]; unfold hh
    have hm : MeasurableSet (Hex ∩ Sec) := PartA2.measurableSet_Hex.inter measurableSet_Sec
    have i : ∀ l, IntegrableOn (fun y => p l * fM z y + q l * fN z y) (Band b15 l) := fun l =>
      ((good_fM.integrableOn (Band_subset b15 l) z).const_mul _).add ((good_fN.integrableOn (Band_subset b15 l) z).const_mul _)
    rw [integral_finsetSum _ fun l _ => ((integrable_indicator_iff (SectorAux.measurableSet_Band b15 l)).2 (i l)).integrableOn]
    refine sum_congr rfl fun l _ => ?_
    rw [setIntegral_indicator (SectorAux.measurableSet_Band b15 l)]
    congr 2; ext y; simp only [HalfBand, Set.mem_inter_iff]
    exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
  have e : FF p q x = κ * ∑ l ∈ range 3, ∫ y in Band b15 l, (p l * fM x y + q l * fN x y) := by
    rw [FF, ← mul_add, ← sum_add_distrib]
    congr 1; refine sum_congr rfl fun l _ => ?_
    rw [integral_add ((good_fM.integrableOn (Band_subset b15 l) x).const_mul _) ((good_fN.integrableOn (Band_subset b15 l) x).const_mul _), integral_const_mul, integral_const_mul]
  rw [e]; congr 1
  simp only [key]; rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_add_distrib, half, half]
end SigmaFifteen.FarR.OneB
