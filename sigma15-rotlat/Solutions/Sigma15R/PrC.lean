import Solutions.Sigma15R.PrB
import Solutions.Sigma15.OneInt
/-! # Pairs: the pair term as a sum over twelve charts of integrals over direction and square of the length

Chart: `y = (s, s t)`, `0 < s ≤ 1`, `0 ≤ t ≤ 1/3`. -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.FarR
open MeasureTheory SigmaFourteen Finset SigmaFifteen SigmaFifteen.One SigmaFourteen.PartC1

/-- the integrand of a band -/
def gK (l : ℕ) (x y z : PQ) : ℝ := -∑ i, ∑ j, ((q15 l).K i j : ℝ) * (fDN i x z * fDN j y z)
/-- the pair term over a half sector -/
def Gh (x y : PQ) : ℝ := ∑ l ∈ range 3, ∫ z in HalfBand b15 l, gK l x y z

theorem measurable_gK (l : ℕ) (x y : PQ) : Measurable (gK l x y) := by
  have h : ∀ i (x : PQ), Measurable (fDN i x) := fun i x => 
    (SectorAux.measurable_fDN i).comp (f := fun z : PQ => (x, z)) ((measurable_const (a := x)).prodMk measurable_id)
  unfold gK
  exact (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ((h i x).mul (h j y)).const_mul _).neg

theorem gK_bd (l : ℕ) (x y z : PQ) : |gK l x y z| ≤ ∑ i, ∑ j, |((q15 l).K i j : ℝ)| := by
  unfold gK; rw [abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_))
  rw [abs_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (mul_le_one₀ (SectorAux.abs_fDN_le _ _ _) (abs_nonneg _) (SectorAux.abs_fDN_le _ _ _))

theorem gK_sym {g : PQ → PQ} (h : PartC1.Sym g) (l : ℕ) (x y z : PQ) : gK l (g x) (g y) (g z) = gK l x y z := by
  unfold gK; simp only [SectorAux.Sym_fDN h]

theorem Fp_eq (x y : PQ) : Fp x y = κ * ∑ k ∈ range 6, (Gh (rotL^[k] x) (rotL^[k] y) + Gh (refL (rotL^[k] x)) (refL (rotL^[k] y))) := by
  have e : ∀ l, -(∑ i, ∑ j, ((q15 l).K i j : ℝ) * Pr (fDN i) (fDN j) (Band b15 l) x y) = ∫ z in Band b15 l, gK l x y z := fun l => by
    have hi : ∀ i j, IntegrableOn (fun z => ((q15 l).K i j : ℝ) * (fDN i x z * fDN j y z)) (Band b15 l) := fun i j =>
      ((good_fDN i).integrableOn_mul (good_fDN j) (Band_subset b15 l) x y).const_mul _
    unfold gK
    rw [integral_neg, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
    congr 1; refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hi i j]
    refine sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]; rfl
  have e2 : Fp x y = κ * ∑ l ∈ range 3, ∫ z in Band b15 l, gK l x y z := by
    unfold Fp; rw [← mul_neg, ← sum_neg_distrib]; simp only [e]
  rw [e2]; congr 1
  unfold Gh
  simp only [← sum_add_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  exact SectorAux.integral_Band_eq b15 l (measurable_gK l x y) (gK_bd l x y) (fun k => measurable_gK l _ _) (fun k => measurable_gK l _ _)
    (fun k z => (gK_sym (sym_rotL.iterate k) l x y z).symm) (fun k z => (gK_sym (sym_refL.comp (sym_rotL.iterate k)) l x y z).symm)

/-- the band condition on the chart -/
def inB (l : ℕ) (s t : ℝ) : Prop := b15 l ≤ s ^ 2 * (1 + 3 * t ^ 2) ∧ s ^ 2 * (1 + 3 * t ^ 2) < b15 (l + 1)

theorem mem_HalfBand_chart (l : ℕ) {s t : ℝ} (hs : 0 < s) : (s, s * t) ∈ HalfBand b15 l ↔ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 / 3 ∧ inB l s t := by
  have n : nsq (s, s * t) = s ^ 2 * (1 + 3 * t ^ 2) := by simp only [nsq]; ring
  unfold HalfBand Band inB
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_Sec, n]
  constructor
  · rintro ⟨⟨h, b⟩, -, h2, h3⟩
    exact ⟨SectorAux.fst_le_of_Hex h, nonneg_of_mul_nonneg_right h2 hs, by nlinarith, b⟩
  · rintro ⟨h1, h2, h3, b⟩
    have a : 0 ≤ s * t := by positivity
    have c : 3 * (s * t) ≤ s := by nlinarith
    exact ⟨⟨SectorAux.mem_Hex_of a c h1, b⟩, hs, a, c⟩

open Classical in
/-- **integral over a half band in the chart** -/
theorem int_chart (l : ℕ) {F : PQ → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ y, |F y| ≤ C) :
    ∫ z in HalfBand b15 l, F z = ∫ t in Set.Icc (0 : ℝ) (1 / 3), ∫ s in Set.Ioc (0 : ℝ) 1, if inB l s t then F (s, s * t) * s else 0 := by
  have mS := SectorAux.measurableSet_HalfBand b15 l
  have hi : Integrable ((HalfBand b15 l).indicator F) := by
    rw [integrable_indicator_iff mS]
    exact Measure.integrableOn_of_bounded (M := C) (SectorAux.volume_HalfBand_ne b15 l) hF.aestronglyMeasurable (.of_forall hC)
  rw [← integral_indicator mS]
  rw [show (volume : Measure PQ) = (volume : Measure ℝ).prod volume from rfl] at hi ⊢
  rw [integral_prod _ hi]
  have inner : ∀ s : ℝ, ∫ q, (HalfBand b15 l).indicator F (s, q) = (Set.Ioc (0 : ℝ) 1).indicator (fun s => ∫ t in Set.Icc (0 : ℝ) (1 / 3), if inB l s t then F (s, s * t) * s else 0) s := fun s => by
    by_cases hs : 0 < s
    · have h := Measure.integral_comp_mul_left (fun q => (HalfBand b15 l).indicator F (s, q)) s
      rw [abs_of_pos (inv_pos.2 hs), smul_eq_mul] at h
      have h2 : ∫ q, (HalfBand b15 l).indicator F (s, q) = ∫ t, (HalfBand b15 l).indicator F (s, s * t) * s := by
        rw [integral_mul_const, h]; field_simp
      rw [h2, Set.indicator_apply]
      split_ifs with h1
      · rw [← integral_indicator measurableSet_Icc]
        congr 1; funext t
        simp only [Set.indicator_apply, mem_HalfBand_chart l hs, Set.mem_Icc]
        by_cases a : 0 ≤ t ∧ t ≤ 1 / 3 <;> by_cases b : inB l s t <;> simp_all
      · have : ¬ s ≤ 1 := fun h => h1 ⟨hs, h⟩
        simp only [Set.indicator_apply, mem_HalfBand_chart l hs]
        simp [this]
    · rw [Set.indicator_of_notMem (fun h => hs h.1)]
      have : ∀ q, (HalfBand b15 l).indicator F (s, q) = 0 := fun q => Set.indicator_of_notMem (fun h => hs ((mem_Sec _).1 h.2).1) _
      simp [this]
  simp only [inner]
  rw [integral_indicator measurableSet_Ioc]
  refine integral_integral_swap ?_
  have mB : MeasurableSet {z : ℝ × ℝ | inB l z.1 z.2} := by
    have m : Measurable fun z : ℝ × ℝ => z.1 ^ 2 * (1 + 3 * z.2 ^ 2) := by fun_prop
    exact (measurableSet_le measurable_const m).inter (measurableSet_lt m measurable_const)
  have fin : IsFiniteMeasure ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) (1 / 3)))) := inferInstance
  refine Integrable.of_bound (C := C) (Measurable.aestronglyMeasurable ?_) ?_
  · exact Measurable.ite mB ((hF.comp (measurable_fst.prodMk (measurable_fst.mul measurable_snd))).mul measurable_fst) measurable_const
  · rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Icc)]
    refine .of_forall fun z hz => ?_
    have c0 := (abs_nonneg _).trans (hC 0)
    simp only [Function.uncurry]
    split_ifs
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos hz.1.1]
      exact (mul_le_of_le_one_right (abs_nonneg _) hz.1.2).trans (hC _)
    · simpa using c0
end SigmaFifteen.FarR
