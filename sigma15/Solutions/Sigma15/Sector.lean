import Solutions.Sigma15.Defs
import Solutions.Sigma14.PartC1
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
/-! Part C: all directions from the sector of 30 degrees, and the measure in direction and level. -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen
open MeasureTheory SigmaFourteen PartC1

/-- the sector `0 ≤ arg y ≤ 30°` of the band -/
def HalfBand (b : ℕ → ℝ) (l : ℕ) : Set PQ := Band b l ∩ Sec

/-- The pair mean over one half sector; the rotation in units of a whole turn. -/
def half2 (f g : PQ → PQ → ℝ) (R : Set PQ) (r s θ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∫ y in R, f (circ r (2 * Real.pi * t)) y * g (circ s (2 * Real.pi * t + θ)) y

/-- The one-distance mean over one half sector. -/
def half1 (f : PQ → PQ → ℝ) (R : Set PQ) (r : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, ∫ y in R, f (circ r (2 * Real.pi * t)) y

/-! ### Measurability and bounds of the weights -/

namespace SectorAux

theorem measurableSet_WM_prod : MeasurableSet {z : PQ × PQ | z.2 ∈ WM z.1} := by
  have h : {z : PQ × PQ | z.2 ∈ WM z.1} = ⋂ (i : ℤ) (j : ℤ),
      {z | 2 * ip z.2 (z.1 + latPt i j) ≤ √(nsq z.2) * nsq (z.1 + latPt i j)} := by
    ext z; simp [WM]
  rw [h]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => measurableSet_le ?_ ?_
  · unfold ip; fun_prop
  · unfold nsq; fun_prop

theorem measurable_fM : Measurable fun z : PQ × PQ => fM z.1 z.2 := by
  unfold fM; exact Measurable.ite measurableSet_WM_prod measurable_const measurable_const

theorem measurable_fN : Measurable fun z : PQ × PQ => fN z.1 z.2 := by
  unfold fN; exact Measurable.ite PartA2.measurableSet_W_prod measurable_const measurable_const

theorem measurable_fDN (i : Fin 2) : Measurable fun z : PQ × PQ => fDN i z.1 z.2 := by
  unfold fDN
  split_ifs
  · exact measurable_fM.sub measurable_fN
  · exact measurable_fN

theorem abs_fM_le (x y : PQ) : |fM x y| ≤ 1 := by unfold fM; split_ifs <;> simp
theorem abs_fN_le (x y : PQ) : |fN x y| ≤ 1 := by unfold fN; split_ifs <;> simp
theorem abs_fDN_le (i : Fin 2) (x y : PQ) : |fDN i x y| ≤ 1 := by
  unfold fDN fM fN; split_ifs <;> simp

theorem Sym_mem_WM {g : PQ → PQ} (h : Sym g) (x y : PQ) : g y ∈ WM (g x) ↔ y ∈ WM x := by
  simp only [WM, Set.mem_ofPred_eq]
  rw [h.forall_iff x (fun z => 2 * SigmaFourteen.ip (g y) z ≤ √(SigmaFourteen.nsq (g y)) * SigmaFourteen.nsq z)]
  simp only [h.ip, h.nsq]

theorem Sym_fM {g : PQ → PQ} (h : Sym g) (x y : PQ) : fM (g x) (g y) = fM x y := by
  classical
  unfold fM; exact if_congr (Sym_mem_WM h x y) rfl rfl
theorem Sym_fN {g : PQ → PQ} (h : Sym g) (x y : PQ) : fN (g x) (g y) = fN x y := by
  classical
  unfold fN; exact if_congr (h.mem_W x y) rfl rfl
theorem Sym_fDN {g : PQ → PQ} (h : Sym g) (i : Fin 2) (x y : PQ) : fDN i (g x) (g y) = fDN i x y := by
  unfold fDN; rw [Sym_fM h, Sym_fN h]

theorem measurableSet_Band (b : ℕ → ℝ) (l : ℕ) : MeasurableSet (Band b l) :=
  PartA2.measurableSet_Hex.inter ((measurableSet_le measurable_const PartA2.measurable_nsq).inter
    (measurableSet_lt PartA2.measurable_nsq measurable_const))

theorem measurableSet_HalfBand (b : ℕ → ℝ) (l : ℕ) : MeasurableSet (HalfBand b l) :=
  (measurableSet_Band b l).inter measurableSet_Sec

theorem Sym_mem_Band {g : PQ → PQ} (h : Sym g) (b : ℕ → ℝ) (l : ℕ) (y : PQ) : g y ∈ Band b l ↔ y ∈ Band b l := by
  simp only [Band, Set.mem_ofPred_eq, h.mem_Hex, h.nsq]

theorem volume_Band_ne (b : ℕ → ℝ) (l : ℕ) : volume (Band b l) ≠ ⊤ := PartA2.ne_top_of_subset fun _ h => h.1
theorem volume_HalfBand_ne (b : ℕ → ℝ) (l : ℕ) : volume (HalfBand b l) ≠ ⊤ :=
  PartA2.ne_top_of_subset fun _ h => h.1.1

/-! ### The twelve sectors -/

theorem ae_line (a c : ℝ) (h : a ≠ 0 ∨ c ≠ 0) : ∀ᵐ y : PQ, a * y.1 + c * y.2 ≠ 0 := by
  rw [ae_iff]
  refine measure_mono_null ?_ (PartA1.volume_line (l := (a, c / 3)) ?_ 0)
  · intro y hy
    simp only [Set.mem_ofPred_eq, ip, not_not] at hy ⊢
    linear_combination 2 * hy
  · intro e
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    simp only [Prod.fst_zero, Prod.snd_zero] at e1 e2
    rcases h with h | h
    · exact h e1
    · exact h (by linarith)

open Classical in
theorem twelve : ∀ᵐ y : PQ, ∑ k ∈ Finset.range 6,
    ((if rotL^[k] y ∈ Sec then (1 : ℝ) else 0) + if refL (rotL^[k] y) ∈ Sec then (1 : ℝ) else 0) = 1 := by
  filter_upwards [ae_line 1 0 (by simp), ae_line 0 1 (by simp), ae_line 1 3 (by simp), ae_line 1 (-3) (by simp),
    ae_line 1 1 (by simp), ae_line 1 (-1) (by simp)] with y a1 a2 a3 a4 a5 a6
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := rot_iter y
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3, h4, h5, mem_Sec, refL]
  clear h0 h1 h2 h3 h4 h5
  obtain ⟨p, q⟩ := y
  dsimp only at *
  rcases lt_or_gt_of_ne a1 with a1 | a1 <;> rcases lt_or_gt_of_ne a2 with a2 | a2 <;>
    rcases lt_or_gt_of_ne a3 with a3 | a3 <;> rcases lt_or_gt_of_ne a4 with a4 | a4 <;>
    first
    | (exfalso; linarith)
    | (rcases lt_or_gt_of_ne a5 with a5 | a5 <;> rcases lt_or_gt_of_ne a6 with a6 | a6 <;>
        first
        | (exfalso; linarith)
        | (repeat first
            | rw [if_neg (by rintro ⟨h1, h2, h3⟩; linarith)]
            | rw [if_pos (by refine ⟨?_, ?_, ?_⟩ <;> linarith)]
           norm_num))

/-- integral over the band as a sum over twelve half sectors -/
theorem integral_Band_eq (b : ℕ → ℝ) (l : ℕ) {F : PQ → ℝ} {G G' : ℕ → PQ → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ y, |F y| ≤ C)
    (hG : ∀ k, Measurable (G k)) (hG' : ∀ k, Measurable (G' k))
    (e : ∀ k y, F y = G k (rotL^[k] y)) (e' : ∀ k y, F y = G' k (refL (rotL^[k] y))) :
    ∫ y in Band b l, F y = ∑ k ∈ Finset.range 6, ((∫ y in HalfBand b l, G k y) + ∫ y in HalfBand b l, G' k y) := by
  classical
  have key : ∀ {g : PQ → PQ} (_ : Sym g) {G : PQ → ℝ} (_ : Measurable G) (_ : ∀ y, F y = G (g y)),
      Integrable (fun y => (Band b l).indicator F y * if g y ∈ Sec then (1 : ℝ) else 0) ∧
      ∫ y, (Band b l).indicator F y * (if g y ∈ Sec then (1 : ℝ) else 0) = ∫ y in HalfBand b l, G y := by
    intro g hg G hG e
    have e1 : (fun y => (Band b l).indicator F y * if g y ∈ Sec then (1 : ℝ) else 0) =
        fun y => (HalfBand b l).indicator G (g y) := by
      funext y
      simp only [Set.indicator, HalfBand, Set.mem_inter_iff, Sym_mem_Band hg, ← e]
      split_ifs <;> simp_all
    have hm : Measurable ((HalfBand b l).indicator G) := hG.indicator (measurableSet_HalfBand b l)
    constructor
    · have : (fun y => (Band b l).indicator F y * if g y ∈ Sec then (1 : ℝ) else 0) =
          (Band b l ∩ g ⁻¹' Sec).indicator F := by
        funext y
        simp only [Set.indicator, Set.mem_inter_iff, Set.mem_preimage]
        split_ifs <;> simp_all
      rw [this, integrable_indicator_iff ((measurableSet_Band b l).inter (hg.mp.measurable measurableSet_Sec))]
      exact Measure.integrableOn_of_bounded (M := C) (PartA2.ne_top_of_subset fun _ h => h.1.1) hF.aestronglyMeasurable
        (.of_forall fun y => hC y)
    · rw [e1, ← integral_indicator (measurableSet_HalfBand b l)]
      conv_rhs => rw [← hg.mp.map_eq]
      rw [integral_map hg.mp.measurable.aemeasurable hm.aestronglyMeasurable]
  have k1 := fun k => key (sym_rotL.iterate k) (hG k) (e k)
  have k2 := fun k => key (sym_refL.comp (sym_rotL.iterate k)) (hG' k) (e' k)
  simp only [Function.comp] at k2
  rw [← integral_indicator (measurableSet_Band b l)]
  calc ∫ y, (Band b l).indicator F y = ∫ y, ∑ k ∈ Finset.range 6,
        (((Band b l).indicator F y * if rotL^[k] y ∈ Sec then (1 : ℝ) else 0) +
          (Band b l).indicator F y * if refL (rotL^[k] y) ∈ Sec then (1 : ℝ) else 0) := by
        refine integral_congr_ae ?_
        filter_upwards [twelve] with y hy
        simp only [← mul_add, ← Finset.mul_sum, hy, mul_one]
    _ = _ := by
        refine (integral_finsetSum _ fun k _ => (k1 k).1.add (k2 k).1).trans (Finset.sum_congr rfl fun k _ => ?_)
        simp only [Pi.add_apply]
        rw [integral_add (k1 k).1 (k2 k).1, (k1 k).2, (k2 k).2]

theorem mean_eq_half (b : ℕ → ℝ) (l : ℕ) {H H' : ℝ → PQ → ℝ} (hH : Measurable fun z : ℝ × PQ => H z.1 z.2)
    (hH' : Measurable fun z : ℝ × PQ => H' z.1 z.2) {C : ℝ} (hC : ∀ α y, |H α y| ≤ C) (hC' : ∀ α y, |H' α y| ≤ C)
    (p : ∀ α y, H (α + 2 * Real.pi) y = H α y) (p' : ∀ α y, H' (α + 2 * Real.pi) y = H' α y)
    (e : ∀ α y, H (α - Real.pi / 3) (rotL y) = H α y) (e' : ∀ α y, H' (-α) (refL y) = H α y) :
    (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), ∫ y in Band b l, H α y =
      6 * ((∫ t in (0 : ℝ)..1, ∫ y in HalfBand b l, H (2 * Real.pi * t) y) +
        ∫ t in (0 : ℝ)..1, ∫ y in HalfBand b l, H' (2 * Real.pi * t) y) := by
  have ek : ∀ (k : ℕ) α y, H (α - k * (Real.pi / 3)) (rotL^[k] y) = H α y := by
    intro k
    induction k with
    | zero => intro α y; simp
    | succ k ih =>
      intro α y
      rw [Function.iterate_succ_apply', ← ih α y, ← e (α - k * (Real.pi / 3))]
      congr 1; push_cast; ring
  have hs : ∀ α, ∫ y in Band b l, H α y = ∑ k ∈ Finset.range 6,
      ((∫ y in HalfBand b l, H (α - k * (Real.pi / 3)) y) + ∫ y in HalfBand b l, H' (-(α - k * (Real.pi / 3))) y) := fun α =>
    integral_Band_eq b l (hH.comp measurable_prodMk_left) (hC α) (fun k => hH.comp measurable_prodMk_left)
      (fun k => hH'.comp measurable_prodMk_left) (fun k y => (ek k α y).symm) (fun k y => by rw [e', ek])
  have gen : ∀ {H : ℝ → PQ → ℝ} (_ : Measurable fun z : ℝ × PQ => H z.1 z.2) (_ : ∀ α y, |H α y| ≤ C)
      (_ : ∀ α y, H (α + 2 * Real.pi) y = H α y), ∃ Φ : ℝ → ℝ, (∀ α, ∫ y in HalfBand b l, H α y = Φ α) ∧
        Function.Periodic Φ (2 * Real.pi) ∧ Measurable Φ ∧ ∃ D, ∀ α, |Φ α| ≤ D := by
    intro H hH hC p
    refine ⟨fun α => ∫ y in HalfBand b l, H α y, fun _ => rfl, fun α => by simp only [p], ?_, C * volume.real (HalfBand b l), ?_⟩
    · exact (MeasureTheory.StronglyMeasurable.integral_prod_right' (ν := volume.restrict (HalfBand b l)) hH.stronglyMeasurable).measurable
    · intro α
      rw [← Real.norm_eq_abs]
      exact norm_setIntegral_le_of_norm_le_const (volume_HalfBand_ne b l).lt_top fun y _ => (Real.norm_eq_abs _).trans_le (hC α y)
  obtain ⟨Φ, h1, h2, h3, D, h4⟩ := gen hH hC p
  obtain ⟨Ψ, g1, g2, g3, E, g4⟩ := gen hH' hC' p'
  simp only [hs, h1, g1]
  have ii : ∀ {f : ℝ → ℝ} {D : ℝ} (_ : Measurable f) (_ : ∀ α, |f α| ≤ D) (a b : ℝ), IntervalIntegrable f volume a b := by
    intro f D hf hD a b
    exact (intervalIntegrable_const (c := D)).mono_fun hf.aestronglyMeasurable
      (.of_forall fun α => (hD α).trans (le_abs_self D))
  have pi0 := Real.pi_ne_zero
  have c1 : ∀ k : ℕ, ∫ α in (0 : ℝ)..(2 * Real.pi), Φ (α - k * (Real.pi / 3)) = ∫ α in (0 : ℝ)..(2 * Real.pi), Φ α := by
    intro k
    rw [intervalIntegral.integral_comp_sub_right Φ,
      show 2 * Real.pi - k * (Real.pi / 3) = (0 - k * (Real.pi / 3)) + 2 * Real.pi by ring,
      h2.intervalIntegral_add_eq _ 0, zero_add]
  have c2 : ∀ k : ℕ, ∫ α in (0 : ℝ)..(2 * Real.pi), Ψ (-(α - k * (Real.pi / 3))) = ∫ α in (0 : ℝ)..(2 * Real.pi), Ψ α := by
    intro k
    rw [intervalIntegral.integral_comp_sub_right (fun α => Ψ (-α)), intervalIntegral.integral_comp_neg,
      show -(0 - k * (Real.pi / 3)) = -(2 * Real.pi - k * (Real.pi / 3)) + 2 * Real.pi by ring,
      g2.intervalIntegral_add_eq _ 0, zero_add]
  have i1 : ∀ k : ℕ, IntervalIntegrable (fun α => Φ (α - k * (Real.pi / 3))) volume 0 (2 * Real.pi) := fun k =>
    ii (h3.comp (measurable_id.sub_const _)) (fun α => h4 _) _ _
  have i2 : ∀ k : ℕ, IntervalIntegrable (fun α => Ψ (-(α - k * (Real.pi / 3)))) volume 0 (2 * Real.pi) := fun k =>
    ii (g3.comp (measurable_id.sub_const _).neg) (fun α => g4 _) _ _
  rw [intervalIntegral.integral_finsetSum (f := fun (k : ℕ) α => Φ (α - k * (Real.pi / 3)) + Ψ (-(α - k * (Real.pi / 3))))
    fun k _ => (i1 k).add (i2 k)]
  have c3 : ∀ k ∈ Finset.range 6, ∫ α in (0 : ℝ)..(2 * Real.pi), (Φ (α - k * (Real.pi / 3)) + Ψ (-(α - k * (Real.pi / 3)))) =
      (∫ α in (0 : ℝ)..(2 * Real.pi), Φ α) + ∫ α in (0 : ℝ)..(2 * Real.pi), Ψ α := by
    intro k _
    rw [intervalIntegral.integral_add (i1 k) (i2 k), c1, c2]
  rw [Finset.sum_congr rfl c3, Finset.sum_const, Finset.card_range,
    intervalIntegral.integral_comp_mul_left Φ (by positivity : 2 * Real.pi ≠ 0),
    intervalIntegral.integral_comp_mul_left Ψ (by positivity : 2 * Real.pi ≠ 0)]
  simp only [mul_zero, mul_one, nsmul_eq_mul, smul_eq_mul]
  push_cast; ring

theorem mean2_eq_half_aux (b : ℕ → ℝ) (l : ℕ) (r s θ : ℝ) {f g : PQ → PQ → ℝ}
    (hf : Measurable fun z : PQ × PQ => f z.1 z.2) (hg : Measurable fun z : PQ × PQ => g z.1 z.2)
    (cf : ∀ x y, |f x y| ≤ 1) (cg : ∀ x y, |g x y| ≤ 1) (sf : ∀ {h : PQ → PQ}, Sym h → ∀ x y, f (h x) (h y) = f x y)
    (sg : ∀ {h : PQ → PQ}, Sym h → ∀ x y, g (h x) (h y) = g x y) :
    mean2 f g (Band b l) r s θ = 6 * (half2 f g (HalfBand b l) r s θ + half2 f g (HalfBand b l) r s (-θ)) := by
  have hm : ∀ θ : ℝ, Measurable fun z : ℝ × PQ => f (circ r z.1) z.2 * g (circ s (z.1 + θ)) z.2 := by
    intro θ
    have a1 : Measurable fun z : ℝ × PQ => (circ r z.1, z.2) :=
      ((PartA2.continuous_circ r).measurable.comp measurable_fst).prodMk measurable_snd
    have a2 : Measurable fun z : ℝ × PQ => (circ s (z.1 + θ), z.2) :=
      ((PartA2.continuous_circ s).measurable.comp (measurable_fst.add_const θ)).prodMk measurable_snd
    exact (hf.comp a1).mul (hg.comp a2)
  have hc : ∀ θ α y, |f (circ r α) y * g (circ s (α + θ)) y| ≤ 1 := by
    intro θ α y
    rw [abs_mul]; exact mul_le_one₀ (cf _ _) (abs_nonneg _) (cg _ _)
  have hp : ∀ θ α y, f (circ r (α + 2 * Real.pi)) y * g (circ s (α + 2 * Real.pi + θ)) y =
      f (circ r α) y * g (circ s (α + θ)) y := by
    intro θ α y
    rw [PartA2.circ_periodic r α, add_right_comm, PartA2.circ_periodic s]
  refine mean_eq_half b l (H := fun α y => f (circ r α) y * g (circ s (α + θ)) y)
    (H' := fun α y => f (circ r α) y * g (circ s (α + -θ)) y) (hm θ) (hm (-θ)) (hc θ) (hc (-θ)) (hp θ) (hp (-θ)) ?_ ?_
  · intro α y
    rw [show α - Real.pi / 3 + θ = α + θ - Real.pi / 3 by ring, ← rotL_circ, ← rotL_circ, sf sym_rotL, sg sym_rotL]
  · intro α y
    rw [← neg_add, ← refL_circ, ← refL_circ, sf sym_refL, sg sym_refL]

end SectorAux
open SectorAux

/-- Six sectors of 60 degrees, each made of a half sector and its mirror image. -/
theorem mean2_eq_half (b : ℕ → ℝ) (l : ℕ) (hb : 0 < b l) (i j : Fin 2) (r s θ : ℝ) :
    mean2 (fDN i) (fDN j) (Band b l) r s θ =
      6 * (half2 (fDN i) (fDN j) (HalfBand b l) r s θ + half2 (fDN i) (fDN j) (HalfBand b l) r s (-θ)) :=
  mean2_eq_half_aux b l r s θ (measurable_fDN i) (measurable_fDN j) (abs_fDN_le i) (abs_fDN_le j)
    (fun h => Sym_fDN h i) fun h => Sym_fDN h j

namespace SectorAux

theorem mean1_eq_half_aux (b : ℕ → ℝ) (l : ℕ) (r : ℝ) {f : PQ → PQ → ℝ} (hf : Measurable fun z : PQ × PQ => f z.1 z.2)
    (hC : ∀ x y, |f x y| ≤ 1) (hs : ∀ {g : PQ → PQ}, Sym g → ∀ x y, f (g x) (g y) = f x y) :
    mean1 f (Band b l) r = 12 * half1 f (HalfBand b l) r := by
  have hm : Measurable fun z : ℝ × PQ => f (circ r z.1) z.2 :=
    hf.comp (((PartA2.continuous_circ r).measurable.comp measurable_fst).prodMk measurable_snd)
  have h := mean_eq_half b l (H := fun α y => f (circ r α) y) (H' := fun α y => f (circ r α) y) hm hm
    (fun _ _ => hC _ _) (fun _ _ => hC _ _) (fun α y => by rw [PartA2.circ_periodic r α])
    (fun α y => by rw [PartA2.circ_periodic r α]) (fun α y => by rw [← rotL_circ, hs sym_rotL])
    (fun α y => by rw [← refL_circ, hs sym_refL])
  unfold mean1 half1
  rw [h]; ring

end SectorAux
open SectorAux

theorem mean1_eq_half (b : ℕ → ℝ) (l : ℕ) (hb : 0 < b l) (r : ℝ) :
    mean1 fM (Band b l) r = 12 * half1 fM (HalfBand b l) r ∧ mean1 fN (Band b l) r = 12 * half1 fN (HalfBand b l) r :=
  ⟨mean1_eq_half_aux b l r measurable_fM abs_fM_le Sym_fM, mean1_eq_half_aux b l r measurable_fN abs_fN_le Sym_fN⟩

theorem volume_Band_eq_half (b : ℕ → ℝ) (l : ℕ) (hb : 0 < b l) : volume.real (Band b l) = 12 * volume.real (HalfBand b l) := by
  have h := integral_Band_eq b l (F := fun _ => 1) (G := fun _ _ => 1) (G' := fun _ _ => 1) (C := 1) measurable_const
    (by simp) (fun _ => measurable_const) (fun _ => measurable_const) (fun _ _ => rfl) (fun _ _ => rfl)
  simp only [setIntegral_const, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  rw [h]; push_cast; ring

/-! ### Directions -/

/-- The part of the hexagon with direction in `[u₀, u₁)` and `lo ≤ |y|² < hi`. -/
def Bin (u₀ u₁ lo hi : ℝ) : Set PQ :=
  {y | y ∈ Hex ∧ lo ≤ nsq y ∧ nsq y < hi ∧ ∃ u ∈ Set.Ico u₀ u₁, y = circ √(nsq y) u}

namespace SectorAux

/-- the direction of a point of the right half plane -/
def dir (y : PQ) : ℝ := Real.arctan (√3 * y.2 / y.1)

theorem measurable_dir : Measurable dir := by
  unfold dir
  exact Real.continuous_arctan.measurable.comp ((measurable_snd.const_mul _).div measurable_fst)

theorem circ_dir {y : PQ} (hy : 0 < y.1) : y = circ √(nsq y) (dir y) := by
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have h30 : √3 ≠ (0 : ℝ) := by positivity
  have hn : √(nsq y) = y.1 * √(1 + (√3 * y.2 / y.1) ^ 2) := by
    rw [show nsq y = y.1 ^ 2 * (1 + (√3 * y.2 / y.1) ^ 2) by
      rw [div_pow, mul_pow, h3, nsq]; field_simp, Real.sqrt_mul (by positivity), Real.sqrt_sq hy.le]
  have hs : √(1 + (√3 * y.2 / y.1) ^ 2) ≠ 0 := by positivity
  rw [hn]
  ext
  · simp only [circ, dir, Real.cos_arctan]; field_simp
  · simp only [circ, dir, Real.sin_arctan]; field_simp

theorem dir_circ {ρ u : ℝ} (hρ : 0 < ρ) (h0 : -(Real.pi / 2) < u) (h1 : u < Real.pi / 2) :
    0 < (circ ρ u).1 ∧ dir (circ ρ u) = u := by
  have hc := Real.cos_pos_of_mem_Ioo ⟨h0, h1⟩
  have h30 : √3 ≠ (0 : ℝ) := by positivity
  refine ⟨mul_pos hρ hc, ?_⟩
  have : √3 * (circ ρ u).2 / (circ ρ u).1 = Real.tan u := by
    rw [Real.tan_eq_sin_div_cos]; simp only [circ]; field_simp
  rw [dir, this, Real.arctan_tan h0 h1]

theorem nsq_circ (ρ u : ℝ) : nsq (circ ρ u) = ρ ^ 2 := by
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  simp only [nsq, circ, div_pow, h3]
  linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq u

theorem direction_iff {u₀ u₁ : ℝ} (h0 : 0 ≤ u₀) (h1 : u₁ ≤ Real.pi / 6) {y : PQ} (hy : 0 < nsq y) :
    (∃ u ∈ Set.Ico u₀ u₁, y = circ √(nsq y) u) ↔ 0 < y.1 ∧ dir y ∈ Set.Ico u₀ u₁ := by
  constructor
  · rintro ⟨u, hu, e⟩
    have := Real.pi_pos
    have := dir_circ (Real.sqrt_pos.2 hy) (by linarith [hu.1] : -(Real.pi / 2) < u) (by linarith [hu.2])
    rw [← e] at this
    exact ⟨this.1, this.2.symm ▸ hu⟩
  · rintro ⟨h, hd⟩
    exact ⟨_, hd, circ_dir h⟩

end SectorAux
open SectorAux

theorem measurableSet_Bin (u₀ u₁ lo hi : ℝ) (h0 : 0 ≤ u₀) (h1 : u₁ ≤ Real.pi / 6) : MeasurableSet (Bin u₀ u₁ lo hi) := by
  have e : Bin u₀ u₁ lo hi = Hex ∩ ({y | lo ≤ nsq y} ∩ ({y | nsq y < hi} ∩
      ({y | nsq y = 0 ∧ u₀ < u₁} ∪ {y | 0 < nsq y ∧ 0 < y.1 ∧ dir y ∈ Set.Ico u₀ u₁}))) := by
    ext y
    simp only [Bin, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    have hn : 0 ≤ nsq y := PartA1.nsq_nonneg y
    rcases hn.eq_or_lt with h | h
    · rw [← h]
      simp only [lt_irrefl, false_and, or_false, true_and]
      constructor
      · rintro ⟨u, hu, _⟩; exact hu.1.trans_lt hu.2
      · intro hu
        refine ⟨u₀, ⟨le_rfl, hu⟩, ?_⟩
        have e1 : y.1 = 0 := by rw [nsq] at h; nlinarith [sq_nonneg y.1, sq_nonneg y.2]
        have e2 : y.2 = 0 := by rw [nsq] at h; nlinarith [sq_nonneg y.1, sq_nonneg y.2]
        ext <;> simp [circ, e1, e2]
    · rw [direction_iff h0 h1 h]
      simp only [h, h.ne', false_and, false_or, true_and]
  rw [e]
  have hm := PartA2.measurable_nsq
  refine PartA2.measurableSet_Hex.inter ((measurableSet_le measurable_const hm).inter ((measurableSet_lt hm measurable_const).inter
    (.union ?_ ?_)))
  · exact (measurableSet_eq_fun hm measurable_const).inter (.const _)
  · exact (measurableSet_lt measurable_const hm).inter ((measurableSet_lt measurable_const measurable_fst).inter
      (measurable_dir measurableSet_Ico))

namespace SectorAux

theorem sum_Ico_indicator {u : ℕ → ℝ} (hu : Monotone u) (a : ℝ) (A : ℕ) :
    ∑ i ∈ Finset.range A, (Set.Ico (u i) (u (i + 1))).indicator (fun _ => (1 : ℝ)) a =
      (Set.Ico (u 0) (u A)).indicator (fun _ => (1 : ℝ)) a := by
  induction A with
  | zero => simp
  | succ A ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 := hu (Nat.zero_le A)
    have h2 := hu (Nat.le_succ A)
    clear ih
    simp only [Set.indicator, Set.mem_Ico, Nat.succ_eq_add_one] at h1 h2 ⊢
    generalize u 0 = x at *
    generalize u A = y at *
    generalize u (A + 1) = z at *
    by_cases c1 : x ≤ a <;> by_cases c2 : a < y <;> by_cases c3 : a < z <;>
      by_cases c4 : y ≤ a <;> simp only [c1, c2, c3, c4, and_true, and_false, if_true, if_false] <;>
      first | (norm_num; done) | (exfalso; linarith) | (exfalso; push Not at *; linarith)

theorem dir_mem_iff {y : PQ} (hy : 0 < y.1) (hl : y.1 ≠ 3 * y.2) :
    dir y ∈ Set.Ico 0 (Real.pi / 6) ↔ 0 ≤ y.2 ∧ 3 * y.2 ≤ y.1 := by
  have h3 : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have h30 : (0 : ℝ) < √3 := by positivity
  have e0 : 0 ≤ √3 * y.2 / y.1 ↔ 0 ≤ y.2 := by rw [le_div_iff₀ hy, zero_mul, mul_nonneg_iff_of_pos_left h30]
  rw [Set.mem_Ico, dir, Real.arctan_nonneg, ← arctan_third, Real.arctan_strictMono.lt_iff_lt, e0, div_lt_div_iff₀ hy (by norm_num), show √3 * y.2 * 3 = √3 * (3 * y.2) by ring,
    mul_lt_mul_iff_right₀ h30]
  exact and_congr_right fun _ => ⟨le_of_lt, fun h => lt_of_le_of_ne h (Ne.symm hl)⟩

end SectorAux
open SectorAux

/-- A half band, up to a null set, is the disjoint union of the bins of a subdivision of directions and levels. -/
theorem bins_cover (b : ℕ → ℝ) (l : ℕ) (hb : 0 < b l) (hbl : b l ≤ b (l + 1)) {A B : ℕ} (u v : ℕ → ℝ) (hu : Monotone u) (hv : Monotone v)
    (u0 : u 0 = 0) (uA : u A = Real.pi / 6) (v0 : v 0 = b l) (vB : v B = b (l + 1)) :
    ∀ᵐ y : PQ, (HalfBand b l).indicator (fun _ => (1 : ℝ)) y =
      ∑ i ∈ Finset.range A, ∑ j ∈ Finset.range B, (Bin (u i) (u (i + 1)) (v j) (v (j + 1))).indicator (fun _ => (1 : ℝ)) y := by
  classical
  have hline : ∀ᵐ y : PQ, y.1 ≠ 3 * y.2 := by
    rw [ae_iff]
    refine measure_mono_null ?_ (PartA1.volume_line (l := (1, -1)) (by simp) 0)
    intro y hy
    simp only [Set.mem_ofPred_eq, ip, not_not] at hy ⊢
    rw [hy]; ring
  filter_upwards [hline] with y hl
  by_cases hy : y ∈ Hex ∧ 0 < nsq y ∧ 0 < y.1
  · obtain ⟨hH, hn, h1⟩ := hy
    have e : ∀ i ∈ Finset.range A, ∀ j ∈ Finset.range B,
        (Bin (u i) (u (i + 1)) (v j) (v (j + 1))).indicator (fun _ => (1 : ℝ)) y =
        (Set.Ico (u i) (u (i + 1))).indicator (fun _ => (1 : ℝ)) (dir y) *
          (Set.Ico (v j) (v (j + 1))).indicator (fun _ => (1 : ℝ)) (nsq y) := by
      intro i hi j _
      have hi' : i + 1 ≤ A := Finset.mem_range.1 hi
      have hd := direction_iff (u0 ▸ hu (Nat.zero_le i)) (uA ▸ hu hi') hn
      simp only [Set.indicator, Bin, Set.mem_ofPred_eq, hH, true_and, Set.mem_Ico]
      split_ifs <;> simp_all
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl (e i hi)]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    rw [sum_Ico_indicator hu, sum_Ico_indicator hv, u0, uA, v0, vB]
    have hd := dir_mem_iff h1 hl
    simp only [Set.indicator, hd]
    simp only [HalfBand, Band, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_Sec, hH, h1, true_and, Set.mem_Ico]
    split_ifs <;> simp_all
  · have hv0 : ∀ j, 0 < v j := fun j => hb.trans_le (v0 ▸ hv (Nat.zero_le j))
    rw [Set.indicator_of_notMem, Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => ?_]
    · refine Set.indicator_of_notMem (fun h => hy ?_) _
      have hi' : i + 1 ≤ A := Finset.mem_range.1 hi
      have hn := (hv0 j).trans_le h.2.1
      exact ⟨h.1, hn, ((direction_iff (u0 ▸ hu (Nat.zero_le i)) (uA ▸ hu hi') hn).1 h.2.2.2).1⟩
    · exact fun h => hy ⟨h.1.1, hb.trans_le h.1.2.1, ((mem_Sec y).1 h.2).1⟩

/-! ### Polar coordinates -/

namespace SectorAux

theorem mem_Hex_of {y : PQ} (h2 : 0 ≤ y.2) (h3 : 3 * y.2 ≤ y.1) (h1 : y.1 ≤ 1) : y ∈ Hex := by
  intro i j
  have a1 : (2 : ℤ) * (2 * i + j) ≤ (2 * i + j) ^ 2 + 3 * j ^ 2 := by
    rcases lt_trichotomy j 0 with hj | rfl | hj
    · nlinarith [sq_nonneg (2 * i + j - 1)]
    · rcases le_or_gt i 0 with h | h <;> nlinarith
    · nlinarith [sq_nonneg (2 * i + j - 1)]
  have a2 : (2 : ℤ) * (2 * i + j + j) ≤ (2 * i + j) ^ 2 + 3 * j ^ 2 := by
    rcases lt_trichotomy j 0 with hj | rfl | hj
    · nlinarith [sq_nonneg (2 * i + j - 1)]
    · rcases le_or_gt i 0 with h | h <;> nlinarith
    · nlinarith [sq_nonneg (2 * i + j - 1)]
  have b1 : (2 : ℝ) * (2 * i + j) ≤ (2 * i + j) ^ 2 + 3 * j ^ 2 := by exact_mod_cast a1
  have b2 : (2 : ℝ) * (2 * i + j + j) ≤ (2 * i + j) ^ 2 + 3 * j ^ 2 := by exact_mod_cast a2
  have b0 : (0 : ℝ) ≤ (2 * i + j) ^ 2 + 3 * j ^ 2 := by positivity
  simp only [ip, nsq, latPt]
  nlinarith [mul_le_mul_of_nonneg_left b1 (sub_nonneg.2 h3), mul_le_mul_of_nonneg_left b2 (by linarith : 0 ≤ 3 * y.2),
    mul_nonneg (sub_nonneg.2 h1) b0]

theorem fst_le_of_Hex {y : PQ} (h : y ∈ Hex) : y.1 ≤ 1 := by
  have := h 1 0
  simp only [ip, nsq, latPt] at this
  push_cast at this
  linarith

/-- In the first half sector only the constraint `p ≤ 1` of the hexagon binds. -/
theorem circ_mem_Hex_iff {ρ u : ℝ} (hρ : 0 ≤ ρ) (h0 : 0 ≤ u) (h1 : u ≤ Real.pi / 6) :
    circ ρ u ∈ Hex ↔ ρ * Real.cos u ≤ 1 := by
  refine ⟨fun h => fst_le_of_Hex h, fun h => ?_⟩
  have hp := Real.pi_pos
  have h3 : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have h30 : (0 : ℝ) < √3 := by positivity
  have hs0 : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  have hs : Real.sin u ≤ 1 / 2 := by
    rw [← Real.sin_pi_div_six]; exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h1
  have hc : √3 / 2 ≤ Real.cos u := by
    rw [← Real.cos_pi_div_six]; exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) h1
  refine mem_Hex_of (by simp only [circ]; positivity) ?_ h
  simp only [circ]
  rw [show 3 * (ρ * Real.sin u / √3) = ρ * (√3 * Real.sin u) by field_simp; linear_combination (-ρ * Real.sin u) * h3]
  exact mul_le_mul_of_nonneg_left (by nlinarith) hρ

/-- `(p, q) ↦ (p, q / √3)` -/
def shr : PQ →ₗ[ℝ] PQ := Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) !![1, 0; 0, (√3)⁻¹]

theorem shr_apply (x : PQ) : shr x = (x.1, x.2 / √3) := by
  rw [shr, Matrix.toLin_finTwoProd_apply]; ext <;> simp; ring

theorem integral_eq_polar {G : PQ → ℝ} (hG : Measurable G) :
    ∫ y, G y = (√3)⁻¹ * ∫ p in polarCoord.target, p.1 * G (circ p.1 p.2) := by
  have h30 : (0 : ℝ) < √3 := by positivity
  have hd : LinearMap.det shr = (√3)⁻¹ := by rw [shr, LinearMap.det_toLin, Matrix.det_fin_two_of]; ring
  have hm := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure PQ) (f := shr) (by rw [hd]; positivity)
  have h1 : ∫ y, G (shr y) = √3 * ∫ y, G y := by
    rw [← integral_map (LinearMap.continuous_of_finiteDimensional shr).measurable.aemeasurable hG.aestronglyMeasurable, hm,
      integral_smul_measure, hd, inv_inv, abs_of_pos h30, ENNReal.toReal_ofReal h30.le, smul_eq_mul]
  have h2 := integral_comp_polarCoord_symm fun y : ℝ × ℝ => G (shr y)
  have h3 : ∫ y, G y = (√3)⁻¹ * ∫ y, G (shr y) := by rw [h1]; field_simp
  rw [h3, ← h2]
  congr 1
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [smul_eq_mul, shr_apply, polarCoord_symm_apply, circ]

end SectorAux
open SectorAux

/-- **The measure in direction and level**: `dy = du dσ / (2 √3)`, the level up to `min hi (1 / cos² u)`. -/
theorem integral_Bin {u₀ u₁ lo hi : ℝ} (h0 : 0 ≤ u₀) (h01 : u₀ ≤ u₁) (h1 : u₁ ≤ Real.pi / 6) (hlo : 0 < lo) (hlh : lo ≤ hi)
    (F : PQ → ℝ) (hF : Measurable F) {C : ℝ} (hC : ∀ y, |F y| ≤ C) :
    ∫ y in Bin u₀ u₁ lo hi, F y =
      (2 * √3)⁻¹ * ∫ u in u₀..u₁, ∫ σ in lo..(max lo (min hi (Real.cos u ^ 2)⁻¹)), F (circ √σ u) := by
  classical
  have hpi := Real.pi_pos
  have hB := measurableSet_Bin u₀ u₁ lo hi h0 h1
  have hcm : Measurable fun p : ℝ × ℝ => circ p.1 p.2 := by unfold circ; fun_prop
  set K : ℝ × ℝ → ℝ := polarCoord.target.indicator fun p => p.1 * (Bin u₀ u₁ lo hi).indicator F (circ p.1 p.2) with hK
  have htm : MeasurableSet polarCoord.target := polarCoord.open_target.measurableSet
  have hKm : Measurable K := (measurable_fst.mul ((hF.indicator hB).comp hcm)).indicator htm
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hKi : Integrable K (volume.prod volume) := by
    have hbox : (volume.prod volume) (Set.Ioc (0 : ℝ) √hi ×ˢ Set.Ioo (-Real.pi) Real.pi) ≠ ⊤ := by
      rw [Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioo]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hi1 : Integrable ((Set.Ioc (0 : ℝ) √hi ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator fun _ => √hi * C) (volume.prod volume) :=
      (integrable_indicator_iff (measurableSet_Ioc.prod measurableSet_Ioo)).2 (integrableOn_const hbox)
    refine hi1.mono' hKm.aestronglyMeasurable (.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]
    by_cases hp : p ∈ polarCoord.target ∧ circ p.1 p.2 ∈ Bin u₀ u₁ lo hi
    · obtain ⟨ht, hb⟩ := hp
      have ht' : 0 < p.1 ∧ -Real.pi < p.2 ∧ p.2 < Real.pi := ht
      have hp1 : p.1 ≤ √hi := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [← nsq_circ p.1 p.2]; exact hb.2.2.1.le
      rw [hK, Set.indicator_of_mem ht, Set.indicator_of_mem hb, Set.indicator_of_mem (by exact ⟨⟨ht'.1, hp1⟩, ht'.2⟩), abs_mul,
        abs_of_pos ht'.1]
      exact mul_le_mul hp1 (hC _) (abs_nonneg _) (Real.sqrt_nonneg _)
    · have : K p = 0 := by
        rw [hK]
        by_cases ht : p ∈ polarCoord.target
        · rw [Set.indicator_of_mem ht, Set.indicator_of_notMem (fun h => hp ⟨ht, h⟩), mul_zero]
        · rw [Set.indicator_of_notMem ht]
      rw [this, abs_zero]
      exact Set.indicator_nonneg (fun _ _ => by positivity) _
  -- the inner integral
  have inner : ∀ u, ∫ ρ, K (ρ, u) = (Set.Ico u₀ u₁).indicator
      (fun u => 2⁻¹ * ∫ σ in lo..(max lo (min hi (Real.cos u ^ 2)⁻¹)), F (circ √σ u)) u := by
    intro u
    by_cases hu : u ∈ Set.Ico u₀ u₁
    swap
    · rw [Set.indicator_of_notMem hu]
      refine integral_eq_zero_of_ae (.of_forall fun ρ => ?_)
      simp only [hK, Pi.zero_apply]
      by_cases ht : (ρ, u) ∈ polarCoord.target
      · rw [Set.indicator_of_mem ht, Set.indicator_of_notMem, mul_zero]
        rintro ⟨_, _, _, w, hw, e⟩
        obtain ⟨hρ, hu1, hu2⟩ : 0 < ρ ∧ -Real.pi < u ∧ u < Real.pi := ht
        simp only [nsq_circ, Real.sqrt_sq hρ.le] at e
        have e1 := congrArg Prod.fst e
        have e2 := congrArg Prod.snd e
        simp only [circ] at e1 e2
        have e1 : Real.cos u = Real.cos w := mul_left_cancel₀ hρ.ne' e1
        have e2 : Real.sin u = Real.sin w := by
          have h30 : √3 ≠ (0 : ℝ) := by positivity
          exact mul_left_cancel₀ hρ.ne' ((div_left_inj' h30).1 e2)
        have : Real.cos (u - w) = 1 := by
          rw [Real.cos_sub, e1, e2]; linear_combination Real.sin_sq_add_cos_sq w
        have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hw.1, hw.2]) (by linarith [hw.1, hw.2])).1 this
        exact hu (by rwa [sub_eq_zero.1 this])
      · rw [Set.indicator_of_notMem ht]
    rw [Set.indicator_of_mem hu]
    have hu0 : 0 ≤ u := h0.trans hu.1
    have hu1 : u ≤ Real.pi / 6 := hu.2.le.trans h1
    have hcos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hc2 : 0 < Real.cos u ^ 2 := by positivity
    set m := max lo (min hi (Real.cos u ^ 2)⁻¹) with hm
    set S : Set ℝ := {σ | lo ≤ σ ∧ σ < hi ∧ σ ≤ (Real.cos u ^ 2)⁻¹} with hS
    have hSm : MeasurableSet S := (measurableSet_le measurable_const measurable_id).inter
      ((measurableSet_lt measurable_id measurable_const).inter (measurableSet_le measurable_id measurable_const))
    set g : ℝ → ℝ := S.indicator fun σ => F (circ √σ u) with hg
    have e1 : ∫ ρ, K (ρ, u) = ∫ ρ in Set.Ioi (0 : ℝ), 2⁻¹ * ((2 * ρ ^ ((2 : ℝ) - 1)) • g (ρ ^ (2 : ℝ))) := by
      rw [← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (.of_forall fun ρ => ?_)
      dsimp only
      by_cases hρ : 0 < ρ
      swap
      · rw [Set.indicator_of_notMem (by exact hρ), hK, Set.indicator_of_notMem]
        exact fun h => hρ h.1
      have ht : (ρ, u) ∈ polarCoord.target := ⟨hρ, by constructor <;> dsimp only <;> linarith⟩
      rw [Set.indicator_of_mem (by exact hρ), hK, Set.indicator_of_mem ht, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
        Real.rpow_two, hg]
      have hiff : circ ρ u ∈ Bin u₀ u₁ lo hi ↔ ρ ^ 2 ∈ S := by
        simp only [Bin, hS, Set.mem_ofPred_eq, nsq_circ, Real.sqrt_sq hρ.le, circ_mem_Hex_iff hρ.le hu0 hu1]
        have : ρ * Real.cos u ≤ 1 ↔ ρ ^ 2 ≤ (Real.cos u ^ 2)⁻¹ := by
          rw [← one_div, le_div_iff₀ hc2, ← mul_pow, sq_le_one_iff₀ (by positivity)]
        rw [this]
        exact ⟨fun h => ⟨h.2.1, h.2.2.1, h.1⟩, fun h => ⟨h.2.2, h.1, h.2.1, u, hu, rfl⟩⟩
      by_cases hb : ρ ^ 2 ∈ S
      · rw [Set.indicator_of_mem hb, Set.indicator_of_mem (hiff.2 hb), Real.sqrt_sq hρ.le, smul_eq_mul]; ring
      · rw [Set.indicator_of_notMem hb, Set.indicator_of_notMem (fun h => hb (hiff.1 h))]; simp
    rw [e1, integral_const_mul, integral_comp_rpow_Ioi_of_pos (g := g) two_pos]
    congr 1
    rw [hg, setIntegral_indicator hSm, intervalIntegral.integral_of_le (le_max_left _ _)]
    refine setIntegral_congr_set ?_
    have n1 : ∀ᵐ σ : ℝ, σ ≠ lo := by simp [ae_iff]
    have n2 : ∀ᵐ σ : ℝ, σ ≠ hi := by simp [ae_iff]
    filter_upwards [n1, n2] with σ a1 a2
    refine propext ?_
    change (0 < σ ∧ lo ≤ σ ∧ σ < hi ∧ σ ≤ (Real.cos u ^ 2)⁻¹) ↔ (lo < σ ∧ σ ≤ m)
    constructor
    · rintro ⟨_, b1, b2, b3⟩
      exact ⟨lt_of_le_of_ne b1 (Ne.symm a1), le_max_of_le_right (le_min b2.le b3)⟩
    · rintro ⟨b1, b2⟩
      have b3 := (le_max_iff.1 b2).resolve_left (not_le.2 b1)
      exact ⟨hlo.trans b1, b1.le, lt_of_le_of_ne (b3.trans (min_le_left _ _)) a2, b3.trans (min_le_right _ _)⟩
  rw [← integral_indicator hB, integral_eq_polar (hF.indicator hB), ← integral_indicator htm]
  rw [Measure.volume_eq_prod, integral_prod_symm K hKi]
  simp only [inner]
  rw [integral_indicator measurableSet_Ico, integral_const_mul, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le h01,
    mul_inv]
  ring

end SigmaFifteen
