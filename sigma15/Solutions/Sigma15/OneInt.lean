import Solutions.Sigma15.OneLens
/-!
# The one-partner term as an integral over the half sector, and its bound by arcs
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen
open MeasureTheory SigmaFourteen Finset

/-- the half sector outside the open unit disk -/
def Hs : Set PQ := {y | y ∈ Hex ∧ y ∈ Sec ∧ 1 ≤ nsq y}
/-- the box `lam ∈ [l₀, l₁)`, `w ∈ [w₀, w₁)` of the coordinates `y = (lam, lam w)` -/
def LW (l₀ l₁ w₀ w₁ : ℝ) : Set PQ := {y | y.1 ∈ Set.Ico l₀ l₁ ∧ y.2 ∈ Set.Ico (y.1 * w₀) (y.1 * w₁)}
/-- `a`: weight of `M`, as a gain -/
def Quad.aM (q : Quad) : ℝ := -(q.cM + q.cMM : ℝ)
/-- `a + c`: weight of `1 - N` -/
def Quad.aN (q : Quad) : ℝ := q.cN + q.cMN + q.cNN
/-- `c` -/
def Quad.cc (q : Quad) : ℝ := q.aN - q.aM

namespace OneArc
open Disks

theorem measurableSet_Hs : MeasurableSet Hs :=
  PartA2.measurableSet_Hex.inter (PartC1.measurableSet_Sec.inter (measurableSet_le measurable_const PartA2.measurable_nsq))
theorem Hs_ne_top : volume Hs ≠ ⊤ := PartA2.ne_top_of_subset fun _ h => h.1

/-- jointly measurable means over the circle -/
theorem meas_mean {f : PQ → PQ → ℝ} (hf : Measurable (Function.uncurry f)) (r : ℝ) :
    Measurable fun y => ∫ t in (0 : ℝ)..1, f (circ r (2 * Real.pi * t)) y := by
  simp only [intervalIntegral.integral_of_le zero_le_one]
  exact (StronglyMeasurable.integral_prod_left' (μ := volume.restrict (Set.Ioc (0 : ℝ) 1)) (f := fun z : ℝ × PQ => f (circ r (2 * Real.pi * z.1)) z.2)
    (hf.comp (((circT_meas r).comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable).measurable

theorem good_one_sub {f : PQ → PQ → ℝ} (hf : Good f) (h0 : ∀ x y, 0 ≤ f x y) : Good fun x y => 1 - f x y :=
  ⟨measurable_const.sub hf.meas, fun x y => abs_le.2 ⟨by linarith [(abs_le.1 (hf.bd x y)).2], by linarith [h0 x y]⟩⟩
theorem fN_mem (x y : PQ) : 0 ≤ fN x y ∧ fN x y ≤ 1 := by unfold fN; split_ifs <;> norm_num
theorem fM_mem (x y : PQ) : 0 ≤ fM x y ∧ fM x y ≤ 1 := by unfold fM; split_ifs <;> norm_num

theorem mean_mem {f : ℝ → ℝ} (h : IntervalIntegrable f volume 0 1) (h0 : ∀ t, 0 ≤ f t ∧ f t ≤ 1) : 0 ≤ ∫ t in (0 : ℝ)..1, f t ∧ ∫ t in (0 : ℝ)..1, f t ≤ 1 := by
  refine ⟨intervalIntegral.integral_nonneg zero_le_one fun t _ => (h0 t).1, ?_⟩
  have := intervalIntegral.integral_mono_on zero_le_one h (intervalIntegrable_const (c := (1 : ℝ))) fun t _ => (h0 t).2
  simpa using this

theorem PN_mem (r : ℝ) (y : PQ) : 0 ≤ PN r y ∧ PN r y ≤ 1 :=
  mean_mem (ii_one_sub good_fN r y) fun _ => ⟨sub_nonneg.2 (fN_mem _ _).2, sub_le_self _ (fN_mem _ _).1⟩
theorem PM_mem (r : ℝ) (y : PQ) : 0 ≤ PM r y ∧ PM r y ≤ 1 :=
  mean_mem (ii_one_sub good_fM r y) fun _ => ⟨sub_nonneg.2 (fM_mem _ _).2, sub_le_self _ (fM_mem _ _).1⟩
theorem ov_mem (r : ℝ) (a b : ℤ × ℤ) (y : PQ) : 0 ≤ ov r a b y ∧ ov r a b y ≤ 1 :=
  mean_mem (ii_ov r y a b) fun _ => ⟨mul_nonneg (dN_mem _ _ _).1 (dN_mem _ _ _).1, mul_le_one₀ (dN_mem _ _ _).2 (dN_mem _ _ _).1 (dN_mem _ _ _).2⟩
theorem hf_mem (r : ℝ) (l z : PQ) : 0 ≤ hf r l z ∧ hf r l z ≤ 1 :=
  ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le, div_le_one_of_le₀ (Real.arccos_le_pi _) Real.pi_pos.le⟩

theorem meas_PN (r : ℝ) : Measurable (PN r) := meas_mean (good_one_sub good_fN fun x y => (fN_mem x y).1).meas r
theorem meas_PM (r : ℝ) : Measurable (PM r) := meas_mean (good_one_sub good_fM fun x y => (fM_mem x y).1).meas r
theorem meas_ov (r : ℝ) (a b : ℤ × ℤ) : Measurable (ov r a b) :=
  meas_mean (f := fun x y => dN x y a * dN x y b) ((meas_dN2 a).mul (meas_dN2 b)) r
theorem meas_hf (r : ℝ) (l : PQ) : Measurable (hf r l) := by
  have h1 : Measurable fun z : PQ => ip z l := by unfold ip; fun_prop
  have h2 : Measurable fun z : PQ => nsq (l - z) := PartA2.measurable_nsq.comp (measurable_const.sub measurable_id)
  exact (Real.continuous_arccos.measurable.comp ((measurable_const.sub (h1.const_mul 2)).div (h2.sqrt.const_mul (2 * r)))).div_const _

/-- `half1` by the mean at a fixed point -/
theorem half1_eq_vol_sub {f : PQ → PQ → ℝ} (hf : Good f) {R : Set PQ} (hfin : volume R ≠ ⊤) (r : ℝ) :
    half1 f R r = volume.real R - ∫ y in R, ∫ t in (0 : ℝ)..1, (1 - f (circ r (2 * Real.pi * t)) y) := by
  have : IsFiniteMeasure (volume.restrict R) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin.lt_top⟩
  have hm : Measurable fun z : ℝ × PQ => f (circ r (2 * Real.pi * z.1)) z.2 := hf.meas.comp (((circT_meas r).comp measurable_fst).prodMk measurable_snd)
  have hi : Integrable (fun z : ℝ × PQ => f (circ r (2 * Real.pi * z.1)) z.2) ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict R)) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z => by simpa using hf.bd _ _)
  have e1 : half1 f R r = ∫ y in R, ∫ t in (0 : ℝ)..1, f (circ r (2 * Real.pi * t)) y := by
    simp only [half1, intervalIntegral.integral_of_le zero_le_one]
    exact integral_integral_swap hi
  have e2 : ∀ y, ∫ t in (0 : ℝ)..1, (1 - f (circ r (2 * Real.pi * t)) y) = 1 - ∫ t in (0 : ℝ)..1, f (circ r (2 * Real.pi * t)) y := fun y => by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (ii_of (f := fun t : ℝ => f (circ r (2 * Real.pi * t)) y) ((hf.meas.comp (measurable_id.prodMk measurable_const)).comp (circT_meas r)) (fun t => hf.bd _ _) _ _)]
    simp
  have i3 : Integrable (fun y => ∫ t in (0 : ℝ)..1, f (circ r (2 * Real.pi * t)) y) (volume.restrict R) := by
    refine Integrable.of_bound (meas_mean hf.meas r).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun y => ?_)
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 1) (f := fun t => f (circ r (2 * Real.pi * t)) y)
      fun t _ => by simpa using hf.bd (circ r (2 * Real.pi * t)) y
    simpa using this
  simp only [e1, e2]
  rw [integral_sub (integrable_const _) i3]
  simp

/-! ### The half sector -/

theorem ae_fst_ne (c : ℝ) : ∀ᵐ y : PQ, y.1 ≠ c := by
  have h : ∀ᵐ x : ℝ, x ≠ c := measure_eq_zero_iff_ae_notMem.1 (by simp : volume ({c} : Set ℝ) = 0)
  exact Measure.quasiMeasurePreserving_fst.ae h

/-- almost every point of the half sector is of the kind treated in `OneLens` -/
theorem ae_Pt1 : ∀ᵐ y : PQ, y ∈ Hs → Pt1 y := by
  filter_upwards [ae_fst_ne 1] with y hy h
  refine ⟨h.1, h.2.2, ?_⟩
  obtain ⟨p0, p1, p2⟩ := (PartC1.mem_Sec y).1 h.2.1
  have h1 := lt_of_le_of_ne (SectorAux.fst_le_of_Hex h.1) hy
  unfold nsq; nlinarith

theorem ae_Pt : ∀ᵐ y : PQ, y ∈ Hs → Pt y := by filter_upwards [ae_Pt1] with y h hy using (h hy).pt

theorem HalfBand_subset {b : ℕ → ℝ} (h1 : 1 ≤ b 0) (hm : Monotone b) (l : ℕ) : HalfBand b l ⊆ Hs := fun _ h =>
  ⟨h.1.1, h.2, (h1.trans (hm (Nat.zero_le l))).trans h.1.2.1⟩

theorem sum_HalfBand {b : ℕ → ℝ} {L : ℕ} (h1 : b 0 = 1) (hm : Monotone b) (hL : 4 / 3 ≤ b L) {g : PQ → ℝ} (hg : IntegrableOn g Hs) :
    ∑ l ∈ range L, ∫ y in HalfBand b l, g y = ∫ y in Hs, g y := by
  have hms : ∀ l, MeasurableSet (HalfBand b l) := fun l => (measurableSet_Band b l).inter PartC1.measurableSet_Sec
  have hdis : ∀ i j, i < j → Disjoint (HalfBand b i) (HalfBand b j) := fun i j hij => Set.disjoint_left.2 fun y hi hj => by
    have := hm (Nat.succ_le_of_lt hij)
    exact absurd (hi.1.2.2.trans_le (this.trans hj.1.2.1)) (lt_irrefl _)
  rw [← integral_biUnion_finset (range L) (fun l _ => hms l) (fun i _ j _ hij => ?_) fun l _ => hg.mono_set (HalfBand_subset h1.ge hm l)]
  · refine setIntegral_congr_set ?_
    filter_upwards [ae_Pt] with y hy
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨l, -, h⟩ := Set.mem_iUnion₂.1 h
      exact HalfBand_subset h1.ge hm l h
    · have h3 := (hy h).2.2.trans_le hL
      have hex : ∃ l, nsq y < b (l + 1) := by
        cases L with
        | zero => exact absurd (h.2.2.trans_lt h3) (by rw [h1]; exact lt_irrefl _)
        | succ L => exact ⟨L, h3⟩
      classical
      have s := Nat.find_spec hex
      refine Set.mem_iUnion₂.2 ⟨Nat.find hex, ?_, ⟨h.1, ?_, s⟩, h.2.1⟩
      · refine mem_range.2 ?_
        by_contra hn
        push Not at hn
        cases L with
        | zero => exact absurd (h.2.2.trans_lt h3) (by rw [h1]; exact lt_irrefl _)
        | succ L => exact Nat.find_min hex (Nat.lt_of_succ_le hn) h3
      · rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
        · rw [h0, h1]; exact h.2.2
        · have := Nat.find_min hex (Nat.sub_lt h0 one_pos)
          rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at this
          exact not_lt.1 this
  · rcases lt_or_gt_of_ne hij with h | h
    · exact hdis i j h
    · exact (hdis j i h).symm

theorem int_mul {u f : PQ → ℝ} {R : Set PQ} (hu : IntegrableOn u R) (hf : Measurable f) (h : ∀ y, 0 ≤ f y ∧ f y ≤ 1) :
    IntegrableOn (fun y => u y * f y) R :=
  Integrable.mul_bdd (c := 1) hu hf.aestronglyMeasurable (Filter.Eventually.of_forall fun y => by rw [Real.norm_of_nonneg (h y).1]; exact (h y).2)

/-- the exact form on the bands -/
theorem Sterm_eq_means (L : ℕ) (b : ℕ → ℝ) (hb : ∀ l, 0 < b l) (q : ℕ → Quad) (r : ℝ) :
    -(Sterm L b q r) = 12 * (-(∑ l ∈ range L, (q l).cc * volume.real (HalfBand b l)) + ∑ l ∈ range L, (q l).aN * (∫ y in HalfBand b l, PN r y) -
      ∑ l ∈ range L, (q l).aM * ∫ y in HalfBand b l, PM r y) := by
  rw [Sterm, ← sum_neg_distrib, ← sum_neg_distrib, ← sum_add_distrib, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  have hfin : volume (HalfBand b l) ≠ ⊤ := PartA2.ne_top_of_subset fun _ h => h.1.1
  rw [(mean1_eq_half b l (hb l) r).1, (mean1_eq_half b l (hb l) r).2, half1_eq_vol_sub good_fM hfin,
    half1_eq_vol_sub good_fN hfin]
  simp only [Quad.cc, Quad.aN, Quad.aM, PN, PM]
  ring

/-- **The one-partner term with bounds of the densities.** -/
theorem Sterm_le {L : ℕ} {b : ℕ → ℝ} (h1 : b 0 = 1) (hm : Monotone b) (hL : 4 / 3 ≤ b L) (q : ℕ → Quad) {u v t : PQ → ℝ}
    (iu : IntegrableOn u Hs) (iv : IntegrableOn v Hs) (it : IntegrableOn t Hs)
    (hu : ∀ l < L, ∀ᵐ y, y ∈ HalfBand b l → (q l).aN ≤ u y) (hv : ∀ l < L, ∀ᵐ y, y ∈ HalfBand b l → v y ≤ (q l).aM)
    (ht : ∀ l < L, ∀ᵐ y, y ∈ HalfBand b l → t y ≤ (q l).cc) (r : ℝ) :
    -(Sterm L b q r) ≤ 12 * (-(∫ y in Hs, t y) + (∫ y in Hs, u y * PN r y) - ∫ y in Hs, v y * PM r y) := by
  have hb : ∀ l, 0 < b l := fun l => zero_lt_one.trans_le (h1.symm.le.trans (hm (Nat.zero_le l)))
  have jN := int_mul iu (meas_PN r) (PN_mem r)
  have jM := int_mul iv (meas_PM r) (PM_mem r)
  rw [Sterm_eq_means L b hb]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have i0 : IntegrableOn (fun y => -t y) Hs := it.neg
  have i1 : IntegrableOn (fun y => -t y + u y * PN r y) Hs := i0.add jN
  have i2 : IntegrableOn (fun y => -t y + u y * PN r y - v y * PM r y) Hs := i1.sub jM
  have e : -(∫ y in Hs, t y) + (∫ y in Hs, u y * PN r y) - ∫ y in Hs, v y * PM r y = ∫ y in Hs, (-t y + u y * PN r y - v y * PM r y) := by
    rw [integral_sub i1 jM, integral_add i0 jN, integral_neg]
  rw [e, ← sum_HalfBand h1 hm hL i2, ← sum_neg_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun l hl => ?_
  have hl := mem_range.1 hl
  have hs := HalfBand_subset h1.ge hm l
  have hfin : volume (HalfBand b l) ≠ ⊤ := PartA2.ne_top_of_subset fun _ h => h.1.1
  have cst : ∀ c : ℝ, IntegrableOn (fun _ : PQ => c) (HalfBand b l) := fun c => integrableOn_const hfin
  have k1 := int_mul (cst (q l).aN) (meas_PN r) (PN_mem r)
  have k2 := int_mul (cst (q l).aM) (meas_PM r) (PM_mem r)
  have k3 : IntegrableOn (fun y => -(q l).cc + (q l).aN * PN r y) (HalfBand b l) := (cst _).add k1
  have e2 : -((q l).cc * volume.real (HalfBand b l)) + (q l).aN * (∫ y in HalfBand b l, PN r y) - (q l).aM * ∫ y in HalfBand b l, PM r y =
      ∫ y in HalfBand b l, (-(q l).cc + (q l).aN * PN r y - (q l).aM * PM r y) := by
    rw [integral_sub k3 k2, integral_add (cst _) k1, setIntegral_const, integral_const_mul, integral_const_mul]
    simp only [smul_eq_mul]; ring
  rw [e2]
  refine setIntegral_mono_on_ae (k3.sub k2) (i2.mono_set hs) ((measurableSet_Band b l).inter PartC1.measurableSet_Sec) ?_
  filter_upwards [hu l hl, hv l hl, ht l hl] with y a1 a2 a3 hy
  have b1 := mul_le_mul_of_nonneg_right (a1 hy) (PN_mem r y).1
  have b2 := mul_le_mul_of_nonneg_right (a2 hy) (PM_mem r y).1
  linarith [a3 hy]

/-- **The bound by arcs**: `F` contains all lattice points with an arc, `G` lists pairs of `F` (each once), `F'` is any finite set. -/
theorem Sterm_le_arcs {L : ℕ} {b : ℕ → ℝ} (h1 : b 0 = 1) (hm : Monotone b) (hL : 4 / 3 ≤ b L) (q : ℕ → Quad) {u v t : PQ → ℝ}
    (iu : IntegrableOn u Hs) (iv : IntegrableOn v Hs) (it : IntegrableOn t Hs)
    (hu : ∀ l < L, ∀ᵐ y, y ∈ HalfBand b l → (q l).aN ≤ u y) (hv : ∀ l < L, ∀ᵐ y, y ∈ HalfBand b l → v y ≤ (q l).aM)
    (ht : ∀ l < L, ∀ᵐ y, y ∈ HalfBand b l → t y ≤ (q l).cc) (hu0 : ∀ᵐ y, y ∈ Hs → 0 ≤ u y) (hv0 : ∀ᵐ y, y ∈ Hs → 0 ≤ v y) {r : ℝ} (hr : 0 < r)
    (F F' : Finset (ℤ × ℤ)) (hF : ∀ a, a ∉ F → ∀ y ∈ Hs, Pt y → NoArc r y a) (G : Finset ((ℤ × ℤ) × (ℤ × ℤ)))
    (hG : ∀ q ∈ G, q.1 ∈ F ∧ q.2 ∈ F ∧ q.1 ≠ q.2 ∧ (q.2, q.1) ∉ G) :
    -(Sterm L b q r) ≤ 12 * (-(∫ y in Hs, t y) + ∑ a ∈ F, (∫ y in Hs, u y * hf r (lp a) y) - ∑ g ∈ G, (∫ y in Hs, u y * ov r g.1 g.2 y) -
      ∑ a ∈ F', ∫ y in Hs, v y * hf r (lp a) (dir y)) := by
  refine (Sterm_le h1 hm hL q iu iv it hu hv ht r).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have i1 : ∀ a ∈ F, IntegrableOn (fun y => u y * hf r (lp a) y) Hs := fun a _ => int_mul iu (meas_hf r _) (hf_mem r _)
  have i2 : ∀ g ∈ G, IntegrableOn (fun y => u y * ov r g.1 g.2 y) Hs := fun g _ => int_mul iu (meas_ov r _ _) (ov_mem r _ _)
  have i3 : ∀ a ∈ F', IntegrableOn (fun y => v y * hf r (lp a) (dir y)) Hs := fun a _ =>
    int_mul iv ((meas_hf r _).comp Arcs.measurable_dir) fun y => hf_mem r _ _
  rw [← integral_finsetSum F i1, ← integral_finsetSum G i2, ← integral_finsetSum F' i3]
  have j1 : (∫ y in Hs, u y * PN r y) ≤ (∫ y in Hs, ∑ a ∈ F, u y * hf r (lp a) y) - ∫ y in Hs, ∑ g ∈ G, u y * ov r g.1 g.2 y := by
    rw [← integral_sub (integrable_finsetSum _ i1) (integrable_finsetSum _ i2)]
    refine setIntegral_mono_on_ae (int_mul iu (meas_PN r) (PN_mem r)) ((integrable_finsetSum _ i1).sub (integrable_finsetSum _ i2)) measurableSet_Hs ?_
    filter_upwards [ae_Pt, hu0] with y a1 a2 hy
    rw [← mul_sum, ← mul_sum, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (PN_le (a1 hy) hr F (fun a ha => hF a ha y hy (a1 hy)) G hG) (a2 hy)
  have j2 : (∫ y in Hs, ∑ a ∈ F', v y * hf r (lp a) (dir y)) ≤ ∫ y in Hs, v y * PM r y := by
    refine setIntegral_mono_on_ae (integrable_finsetSum _ i3) (int_mul iv (meas_PM r) (PM_mem r)) measurableSet_Hs ?_
    filter_upwards [ae_Pt1, hv0] with y a1 a2 hy
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (PM_ge (a1 hy) hr F') (a2 hy)
  linarith

/-! ### The coordinates `y = (lam, lam w)` -/

theorem measurableSet_LW (l₀ l₁ w₀ w₁ : ℝ) : MeasurableSet (LW l₀ l₁ w₀ w₁) :=
  (measurable_fst measurableSet_Ico).inter ((measurableSet_le (measurable_fst.mul_const _) measurable_snd).inter
    (measurableSet_lt measurable_snd (measurable_fst.mul_const _)))

/-- **Change of variables**, volume `= lam dw dlam` -/
theorem integral_LW {l₀ l₁ w₀ w₁ : ℝ} (h0 : 0 < l₀) (hl : l₀ ≤ l₁) (hw : w₀ ≤ w₁) {f : PQ → ℝ} (hf : IntegrableOn f (LW l₀ l₁ w₀ w₁)) :
    ∫ y in LW l₀ l₁ w₀ w₁, f y = ∫ lam in l₀..l₁, ∫ w in w₀..w₁, f (lam, lam * w) * lam := by
  rw [← integral_indicator (measurableSet_LW _ _ _ _), Measure.volume_eq_prod,
    integral_prod _ (by rw [← Measure.volume_eq_prod]; exact (integrable_indicator_iff (measurableSet_LW _ _ _ _)).2 hf),
    intervalIntegral.integral_of_le hl, ← integral_Ico_eq_integral_Ioc, ← integral_indicator measurableSet_Ico]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Set.Ico l₀ l₁
  · have x0 : 0 < x := h0.trans_le hx.1
    have e : (fun y => (LW l₀ l₁ w₀ w₁).indicator f (x, y)) = (Set.Ico (x * w₀) (x * w₁)).indicator fun y => f (x, y) := by
      ext y; simp only [Set.indicator, LW, Set.mem_ofPred_eq, hx, true_and]
    simp only [e]
    rw [integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by gcongr), Set.indicator_of_mem hx,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_comp_mul_left (fun y => f (x, y)) x0.ne', smul_eq_mul]
    field_simp
  · have e : (fun y => (LW l₀ l₁ w₀ w₁).indicator f (x, y)) = fun _ => 0 := by
      ext y; exact Set.indicator_of_notMem (fun h => hx h.1) _
    simp only [e, integral_zero, Set.indicator_of_notMem hx]

/-- the half sector in these coordinates -/
theorem Hs_ae_eq : Hs =ᵐ[volume] (LW (1 - 9 / 64) 1 0 (1 / 3) ∩ {y | 1 ≤ nsq y} : Set PQ) := by
  filter_upwards [ae_fst_ne 1, SectorAux.ae_line 1 (-3) (by simp)] with y a1 a2
  refine propext ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨p0, p1, p2⟩ := (PartC1.mem_Sec y).1 h.2.1
    have h1 := lt_of_le_of_ne (SectorAux.fst_le_of_Hex h.1) a1
    have h2 : 3 * y.2 < y.1 := lt_of_le_of_ne p2 fun e => a2 (by linarith)
    have h3 := h.2.2
    refine ⟨⟨⟨?_, h1⟩, by simpa using p1, by linarith⟩, h3⟩
    unfold nsq at h3; nlinarith
  · obtain ⟨⟨⟨p0, p1⟩, p2, p3⟩, p4⟩ := h
    have p2 : 0 ≤ y.2 := by simpa using p2
    exact ⟨SectorAux.mem_Hex_of p2 (by linarith) p1.le, (PartC1.mem_Sec y).2 ⟨by linarith, p2, by linarith⟩, p4⟩

/-- the whole box region of the half sector -/
def HB : Set PQ := LW (1 - 9 / 64) 1 0 (1 / 3)
theorem HB_Pt {y : PQ} (h : y ∈ HB) : Pt y := by
  obtain ⟨⟨p0, p1⟩, p2, p3⟩ := h
  have p2 : 0 ≤ y.2 := by simpa using p2
  exact ⟨SectorAux.mem_Hex_of p2 (by linarith) p1.le, by unfold nsq; nlinarith, by unfold nsq; nlinarith⟩
theorem HB_ne_top : volume HB ≠ ⊤ := PartA2.ne_top_of_subset fun _ h => (HB_Pt h).1
theorem Hs_ae_le : Hs ≤ᵐ[volume] HB := by filter_upwards [Hs_ae_eq.le] with y h hy using (h hy).1

/-- **The bound by arcs, all integrals over the box region.** `u` may be positive inside of the unit disk, `v` not. -/
theorem Sterm_le_box {L : ℕ} {b : ℕ → ℝ} (h1 : b 0 = 1) (hm : Monotone b) (hL : 4 / 3 ≤ b L) (q : ℕ → Quad) {u v t : PQ → ℝ}
    (iu : IntegrableOn u HB) (iv : IntegrableOn v HB) (it : IntegrableOn t Hs)
    (hu : ∀ l < L, ∀ᵐ y, y ∈ HalfBand b l → (q l).aN ≤ u y) (hv : ∀ l < L, ∀ᵐ y, y ∈ HalfBand b l → v y ≤ (q l).aM)
    (ht : ∀ l < L, ∀ᵐ y, y ∈ HalfBand b l → t y ≤ (q l).cc) (hu0 : ∀ y, 0 ≤ u y) (hv0 : ∀ y, 0 ≤ v y) (hv1 : ∀ y ∈ HB, nsq y < 1 → v y = 0) {r : ℝ} (hr : 0 < r)
    (F F' : Finset (ℤ × ℤ)) (hF : ∀ a, a ∉ F → ∀ y, Pt y → NoArc r y a) (G : Finset ((ℤ × ℤ) × (ℤ × ℤ)))
    (hG : ∀ q ∈ G, q.1 ∈ F ∧ q.2 ∈ F ∧ q.1 ≠ q.2 ∧ (q.2, q.1) ∉ G) :
    -(Sterm L b q r) ≤ 12 * (-(∫ y in Hs, t y) + ∑ a ∈ F, (∫ y in HB, u y * hf r (lp a) y) - ∑ g ∈ G, (∫ y in HB, u y * ov r g.1 g.2 y) -
      ∑ a ∈ F', ∫ y in HB, v y * hf r (lp a) (dir y)) := by
  refine (Sterm_le h1 hm hL q (iu.mono_set_ae Hs_ae_le) (iv.mono_set_ae Hs_ae_le) it hu hv ht r).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have mHB : MeasurableSet HB := measurableSet_LW _ _ _ _
  have i1 : ∀ a ∈ F, IntegrableOn (fun y => u y * hf r (lp a) y) HB := fun a _ => int_mul iu (meas_hf r _) (hf_mem r _)
  have i2 : ∀ g ∈ G, IntegrableOn (fun y => u y * ov r g.1 g.2 y) HB := fun g _ => int_mul iu (meas_ov r _ _) (ov_mem r _ _)
  have i3 : ∀ a ∈ F', IntegrableOn (fun y => v y * hf r (lp a) (dir y)) HB := fun a _ =>
    int_mul iv ((meas_hf r _).comp Arcs.measurable_dir) fun y => hf_mem r _ _
  rw [← integral_finsetSum F i1, ← integral_finsetSum G i2, ← integral_finsetSum F' i3]
  have j0 : (∫ y in Hs, u y * PN r y) ≤ ∫ y in HB, u y * PN r y :=
    setIntegral_mono_set (int_mul iu (meas_PN r) (PN_mem r)) (Filter.Eventually.of_forall fun y => mul_nonneg (hu0 y) (PN_mem r y).1) Hs_ae_le
  have j1 : (∫ y in HB, u y * PN r y) ≤ (∫ y in HB, ∑ a ∈ F, u y * hf r (lp a) y) - ∫ y in HB, ∑ g ∈ G, u y * ov r g.1 g.2 y := by
    rw [← integral_sub (integrable_finsetSum _ i1) (integrable_finsetSum _ i2)]
    refine setIntegral_mono_on (int_mul iu (meas_PN r) (PN_mem r)) ((integrable_finsetSum _ i1).sub (integrable_finsetSum _ i2)) mHB fun y hy => ?_
    rw [← mul_sum, ← mul_sum, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (PN_le (HB_Pt hy) hr F (fun a ha => hF a ha y (HB_Pt hy)) G hG) (hu0 y)
  have j3 : (∫ y in HB, v y * PM r y) = ∫ y in Hs, v y * PM r y := by
    rw [setIntegral_congr_set Hs_ae_eq]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (f := fun y => v y * PM r y) mHB Set.inter_subset_left fun y hy => ?_
    rw [hv1 y hy.1 (not_le.1 fun h => hy.2 ⟨hy.1, h⟩), zero_mul]
  have j2 : (∫ y in HB, ∑ a ∈ F', v y * hf r (lp a) (dir y)) ≤ ∫ y in HB, v y * PM r y := by
    refine setIntegral_mono_on (integrable_finsetSum _ i3) (int_mul iv (meas_PM r) (PM_mem r)) mHB fun y hy => ?_
    rw [← mul_sum]
    by_cases h : 1 ≤ nsq y
    · exact mul_le_mul_of_nonneg_left (PM_ge ⟨(HB_Pt hy).1, h, (HB_Pt hy).2.2⟩ hr F') (hv0 y)
    · rw [hv1 y hy (not_le.1 h), zero_mul, zero_mul]
  linarith

end OneArc
end SigmaFifteen
