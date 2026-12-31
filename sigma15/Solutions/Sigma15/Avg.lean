import Solutions.Sigma15.Defs
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FinCases
/-! Part A, first half: the averaged inequality with all partners credited, and the symmetries of the pair term. -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen
open MeasureTheory SigmaFourteen Finset

/-! ### Measurability and bounds -/

theorem measurableSet_WM_prod : MeasurableSet {z : PQ × PQ | z.2 ∈ WM z.1} := by
  have : {z : PQ × PQ | z.2 ∈ WM z.1} = ⋂ i : ℤ, ⋂ j : ℤ,
      {z : PQ × PQ | 2 * ip z.2 (z.1 + latPt i j) ≤ √(nsq z.2) * nsq (z.1 + latPt i j)} := by
    ext z; simp [WM]
  rw [this]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => measurableSet_le ?_ ?_
  · unfold ip; fun_prop
  · unfold nsq; fun_prop

/-- jointly measurable and bounded by `1` -/
structure Good (f : PQ → PQ → ℝ) : Prop where
  meas : Measurable (Function.uncurry f)
  bd : ∀ x y, |f x y| ≤ 1

theorem good_fM : Good fM where
  meas := by
    classical
    exact Measurable.ite measurableSet_WM_prod measurable_const measurable_const
  bd x y := by unfold fM; split_ifs <;> simp

theorem good_fN : Good fN where
  meas := by
    classical
    exact Measurable.ite PartA2.measurableSet_W_prod measurable_const measurable_const
  bd x y := by unfold fN; split_ifs <;> simp

theorem good_fDN (i : Fin 2) : Good (fDN i) := by
  by_cases h : i = 0
  · have e : fDN i = fun x y => fM x y - fN x y := by ext x y; simp [fDN, h]
    rw [e]
    refine ⟨good_fM.meas.sub good_fN.meas, fun x y => ?_⟩
    unfold fM fN; split_ifs <;> simp
  · have e : fDN i = fN := by ext x y; simp [fDN, h]
    rw [e]; exact good_fN

theorem good_one : Good fun _ _ => 1 := ⟨measurable_const, fun _ _ => by simp⟩

theorem Band_subset (b : ℕ → ℝ) (l : ℕ) : Band b l ⊆ Hex := fun _ h => h.1

theorem measurableSet_Band (b : ℕ → ℝ) (l : ℕ) : MeasurableSet (Band b l) :=
  PartA2.measurableSet_Hex.inter ((measurableSet_le measurable_const PartA2.measurable_nsq).inter
    (measurableSet_lt PartA2.measurable_nsq measurable_const))

theorem measurableSet_Disk : MeasurableSet Disk := measurableSet_lt PartA2.measurable_nsq measurable_const

theorem Good.mul_bd {f g : PQ → PQ → ℝ} (hf : Good f) (hg : Good g) (x x' y : PQ) : ‖f x y * g x' y‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_one₀ (hf.bd _ _) (abs_nonneg _) (hg.bd _ _)

theorem Good.integrableOn_mul {f g : PQ → PQ → ℝ} (hf : Good f) (hg : Good g) {R : Set PQ} (hR : R ⊆ Hex)
    (x x' : PQ) : IntegrableOn (fun y => f x y * g x' y) R := by
  refine Measure.integrableOn_of_bounded (M := 1) (PartA2.ne_top_of_subset hR) ?_ ?_
  · exact ((hf.meas.comp measurable_prodMk_left).mul (hg.meas.comp measurable_prodMk_left)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun y => hf.mul_bd hg x x' y

theorem Good.integrableOn {f : PQ → PQ → ℝ} (hf : Good f) {R : Set PQ} (hR : R ⊆ Hex) (x : PQ) :
    IntegrableOn (f x) R := by
  simpa using hf.integrableOn_mul good_one hR x x

/-! ### Averages over the angle -/

/-- `F` is integrable over a period and its mean is `m`. -/
def HasAvg (F : ℝ → ℝ) (m : ℝ) : Prop :=
  IntervalIntegrable F volume 0 (2 * Real.pi) ∧ ∫ α in (0 : ℝ)..(2 * Real.pi), F α = 2 * Real.pi * m

namespace HasAvg
theorem const (c : ℝ) : HasAvg (fun _ => c) c := ⟨intervalIntegrable_const, by simp⟩
theorem add {F G : ℝ → ℝ} {m m' : ℝ} (h : HasAvg F m) (h' : HasAvg G m') : HasAvg (fun α => F α + G α) (m + m') :=
  ⟨h.1.add h'.1, by rw [intervalIntegral.integral_add h.1 h'.1, h.2, h'.2, mul_add]⟩
theorem mul {F : ℝ → ℝ} {m : ℝ} (c : ℝ) (h : HasAvg F m) : HasAvg (fun α => c * F α) (c * m) :=
  ⟨h.1.const_mul c, by rw [intervalIntegral.integral_const_mul, h.2]; ring⟩
theorem div {F : ℝ → ℝ} {m : ℝ} (c : ℝ) (h : HasAvg F m) : HasAvg (fun α => F α / c) (m / c) := by
  simpa only [div_eq_inv_mul] using h.mul c⁻¹
theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ} {m : ι → ℝ} (h : ∀ i ∈ s, HasAvg (F i) (m i)) :
    HasAvg (fun α => ∑ i ∈ s, F i α) (∑ i ∈ s, m i) :=
  ⟨PartA2.intervalIntegrable_sum s fun i hi => (h i hi).1, by
    rw [intervalIntegral.integral_finsetSum fun i hi => (h i hi).1, mul_sum]
    exact sum_congr rfl fun i hi => (h i hi).2⟩
theorem le {F : ℝ → ℝ} {m c : ℝ} (h : HasAvg F m) (hc : ∀ α, F α ≤ c) : m ≤ c := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have := intervalIntegral.integral_mono hpi.le h.1 (intervalIntegrable_const (c := c)) hc
  rw [h.2] at this
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at this
  exact le_of_mul_le_mul_left this hpi
end HasAvg

theorem integral_period {F : ℝ → ℝ} (hF : Function.Periodic F (2 * Real.pi)) (β : ℝ) :
    ∫ α in (0 : ℝ)..(2 * Real.pi), F (α + β) = ∫ α in (0 : ℝ)..(2 * Real.pi), F α := by
  rw [intervalIntegral.integral_comp_add_right F β]
  have := hF.intervalIntegral_add_eq β 0
  rw [zero_add] at this ⊢
  rwa [add_comm (2 * Real.pi) β]

theorem integral_period_neg {F : ℝ → ℝ} (hF : Function.Periodic F (2 * Real.pi)) :
    ∫ α in (0 : ℝ)..(2 * Real.pi), F (-α) = ∫ α in (0 : ℝ)..(2 * Real.pi), F α := by
  rw [intervalIntegral.integral_comp_neg F]
  have := hF.intervalIntegral_add_eq (-(2 * Real.pi)) 0
  rw [zero_add, neg_add_cancel] at this
  rwa [neg_zero]

/-- the integrand of a pair mean -/
def Pr (f g : PQ → PQ → ℝ) (R : Set PQ) (x x' : PQ) : ℝ := ∫ y in R, f x y * g x' y

theorem Pr_periodic (f g : PQ → PQ → ℝ) (R : Set PQ) (r s a b : ℝ) :
    Function.Periodic (fun α => Pr f g R (circ r (α + a)) (circ s (α + b))) (2 * Real.pi) := fun α => by
  dsimp only
  rw [add_right_comm, PartA2.circ_periodic, add_right_comm, PartA2.circ_periodic]

theorem hasAvg_Pr {f g : PQ → PQ → ℝ} (hf : Good f) (hg : Good g) {R : Set PQ} (hR : R ⊆ Hex) (r s a b : ℝ) :
    HasAvg (fun α => Pr f g R (circ r (α + a)) (circ s (α + b))) (mean2 f g R r s (b - a)) := by
  constructor
  · have hm : Measurable fun α : ℝ => Pr f g R (circ r (α + a)) (circ s (α + b)) := by
      have h1 : Measurable fun z : ℝ × PQ => (circ r (z.1 + a), z.2) :=
        ((PartA2.continuous_circ r).measurable.comp (measurable_fst.add_const a)).prodMk measurable_snd
      have h2 : Measurable fun z : ℝ × PQ => (circ s (z.1 + b), z.2) :=
        ((PartA2.continuous_circ s).measurable.comp (measurable_fst.add_const b)).prodMk measurable_snd
      have : Measurable fun z : ℝ × PQ => f (circ r (z.1 + a)) z.2 * g (circ s (z.1 + b)) z.2 :=
        (hf.meas.comp h1).mul (hg.meas.comp h2)
      exact (this.stronglyMeasurable.integral_prod_right (ν := volume.restrict R)).measurable
    refine (intervalIntegrable_const (c := (2 : ℝ))).mono_fun hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun α => ?_)
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (C := 1) (PartA2.ne_top_of_subset hR).lt_top
      fun y _ => hf.mul_bd hg (circ r (α + a)) (circ s (α + b)) y
    have h2 := PartA2.le_two_of_subset hR
    rw [Real.norm_ofNat]
    unfold Pr
    linarith
  · have h := integral_period (Pr_periodic f g R r s 0 (b - a)) a
    simp only [add_zero, add_assoc, add_sub_cancel] at h
    rw [h, mean2, mul_inv_cancel_left₀ (by positivity)]
    rfl

theorem mean1_eq (f : PQ → PQ → ℝ) (R : Set PQ) (r : ℝ) : mean1 f R r = mean2 f (fun _ _ => 1) R r r 0 := by
  simp [mean1, mean2]

theorem hasAvg_one {f : PQ → PQ → ℝ} (hf : Good f) {R : Set PQ} (hR : R ⊆ Hex) (r a : ℝ) :
    HasAvg (fun α => ∫ y in R, f (circ r (α + a)) y) (mean1 f R r) := by
  have := hasAvg_Pr hf good_one hR r r a a
  simpa only [Pr, mul_one, sub_self, ← mean1_eq] using this

theorem rot_circ (α r β : ℝ) : rot α (circ r β) = circ r (α + β) := by
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have h30 : √3 ≠ (0 : ℝ) := by positivity
  ext
  · simp only [rot, circ, Real.cos_add]; field_simp
  · simp only [rot, circ, Real.sin_add]; field_simp

/-! ### The bound for one position -/

theorem Disk_subset_Hex : Disk ⊆ Hex := by
  intro y hy i j
  have hy : nsq y < 1 := hy
  by_contra hlt
  push Not at hlt
  have hc : nsq (latPt i j) = 4 * ((i ^ 2 + i * j + j ^ 2 : ℤ) : ℝ) := by
    simp only [nsq, latPt]; push_cast; ring
  have hcs : ip y (latPt i j) ^ 2 ≤ nsq y * nsq (latPt i j) := by
    simp only [ip, nsq]
    nlinarith [sq_nonneg (y.1 * (latPt i j).2 - y.2 * (latPt i j).1)]
  have h0 : 0 ≤ i ^ 2 + i * j + j ^ 2 := by nlinarith [sq_nonneg (i + j), sq_nonneg i, sq_nonneg j]
  have hn := PartA1.nsq_nonneg y
  rcases h0.eq_or_lt with h | h
  · rw [hc, ← h] at hcs hlt
    norm_num at hcs hlt
    rw [hcs] at hlt; exact lt_irrefl _ hlt
  · have h1 : (1 : ℝ) ≤ ((i ^ 2 + i * j + j ^ 2 : ℤ) : ℝ) := by exact_mod_cast h
    have h4 : 4 ≤ nsq (latPt i j) := by rw [hc]; linarith
    nlinarith

theorem W_subset_WM {x y : PQ} (hy : 1 ≤ nsq y) (h : y ∈ W x) : y ∈ WM x := fun i j => by
  have h1 := h i j
  have h2 : 1 ≤ √(nsq y) := Real.one_le_sqrt.2 hy
  nlinarith [PartA1.nsq_nonneg (x + latPt i j)]

open Filter Topology in
theorem exists_mem_WM {n : ℕ} {q : Fin n → PQ}
    (hcov : ∀ y : PQ, ∃ k, ∀ i j : ℤ, 1 ≤ nsq (y - q k - latPt i j)) (k : Fin n) {y : PQ}
    (h1 : 1 ≤ nsq y) : ∃ m, m ≠ k ∧ y ∈ WM (q m - q k) := by
  set r := √(nsq y) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by linarith)
  have hr2 : r ^ 2 = nsq y := Real.sq_sqrt (by linarith)
  have hev : ∀ᶠ t : ℝ in 𝓝[<] 1, ∃ m, m ≠ k ∧ (t / r) • y ∈ W (q m - q k) := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
    refine PartA2.exists_mem_W hcov k ?_
    rw [PartA2.nsq_smul, ← hr2, div_pow, div_mul_cancel₀ _ (by positivity)]
    nlinarith [ht.1, ht.2]
  obtain ⟨m, hm⟩ : ∃ m, ∃ᶠ t : ℝ in 𝓝[<] 1, m ≠ k ∧ (t / r) • y ∈ W (q m - q k) := by
    by_contra hcon
    simp only [not_exists, not_frequently] at hcon
    obtain ⟨t, ⟨m, h⟩, ht⟩ := (hev.and (eventually_all.2 hcon)).exists
    exact ht m h
  refine ⟨m, hm.exists.choose_spec.1, fun i j => ?_⟩
  set c := q m - q k + latPt i j
  have ht : Tendsto (fun t : ℝ => t * (2 * ip y c)) (𝓝[<] 1) (𝓝 (1 * (2 * ip y c))) :=
    ((continuous_id.mul continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
  have := le_of_tendsto_of_frequently ht (b := r * nsq c) (hm.mono fun t h => by
    have h' := h.2 i j
    rw [PartA2.ip_smul] at h'
    have h2 := mul_lt_mul_of_pos_left h' hr0
    have h3 : r * (2 * (t / r * ip y c)) = t * (2 * ip y c) := by field_simp
    exact (h3 ▸ h2).le)
  linarith

/-- The quadratic, expanded into single partners and ordered pairs of partners. -/
theorem expand {ι : Type*} [DecidableEq ι] (q : Quad) (s : Finset ι) (x : ι → PQ) {y : PQ} (hy : 1 ≤ nsq y) :
    (q.c0 : ℝ) + ∑ j ∈ s, (((q.cM + q.cMM : ℝ)) * fM (x j) y + ((q.cN + q.cMN + q.cNN : ℝ)) * fN (x j) y) +
      (∑ j ∈ s, ∑ l ∈ s.erase j, ∑ a, ∑ b, q.K a b * (fDN a (x j) y * fDN b (x l) y)) / 2 =
    q.c0 + q.cM * (∑ j ∈ s, fM (x j) y) + q.cN * (∑ j ∈ s, fN (x j) y) + q.cMM * (∑ j ∈ s, fM (x j) y) ^ 2 +
      q.cMN * ((∑ j ∈ s, fM (x j) y) * ∑ j ∈ s, fN (x j) y) + q.cNN * (∑ j ∈ s, fN (x j) y) ^ 2 := by
  have h1 : ∀ j, fM (x j) y * fM (x j) y = fM (x j) y := fun j => by unfold fM; split_ifs <;> simp
  have h2 : ∀ j, fN (x j) y * fN (x j) y = fN (x j) y := fun j => by unfold fN; split_ifs <;> simp
  have h3 : ∀ j, fM (x j) y * fN (x j) y = fN (x j) y := fun j => by
    unfold fM fN
    by_cases h : y ∈ W (x j)
    · simp [h, W_subset_WM hy h]
    · simp [h]
  have hK : ∀ j l, ∑ a, ∑ b, q.K a b * (fDN a (x j) y * fDN b (x l) y) =
      2 * q.cMM * (fM (x j) y * fM (x l) y) + q.cMN * (fM (x j) y * fN (x l) y) +
        q.cMN * (fN (x j) y * fM (x l) y) + 2 * q.cNN * (fN (x j) y * fN (x l) y) := by
    intro j l
    simp only [Fin.sum_univ_two, Quad.K, fDN, if_true, one_ne_zero, if_false]
    ring
  have hD : ∀ j ∈ s, ∑ l ∈ s.erase j, ∑ a, ∑ b, q.K a b * (fDN a (x j) y * fDN b (x l) y) =
      2 * q.cMM * (fM (x j) y * ∑ l ∈ s, fM (x l) y) + q.cMN * (fM (x j) y * ∑ l ∈ s, fN (x l) y) +
        q.cMN * (fN (x j) y * ∑ l ∈ s, fM (x l) y) + 2 * q.cNN * (fN (x j) y * ∑ l ∈ s, fN (x l) y) -
      (2 * q.cMM * fM (x j) y + 2 * q.cMN * fN (x j) y + 2 * q.cNN * fN (x j) y) := by
    intro j hj
    simp only [hK]
    rw [sum_erase_eq_sub hj, h1, h2, h3, mul_comm (fN (x j) y) (fM (x j) y), h3]
    simp only [sum_add_distrib, ← mul_sum]
    ring
  rw [sum_congr rfl hD]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul]
  ring

theorem pointwise {n : ℕ} {q : Fin n → PQ}
    (hcov : ∀ y : PQ, ∃ k, ∀ i j : ℤ, 1 ≤ nsq (y - q k - latPt i j)) (k : Fin n) (c : Quad) (hc : c.Valid n)
    {y : PQ} (hy : 1 ≤ nsq y) :
    (c.c0 : ℝ) + ∑ j ∈ univ.erase k, (((c.cM + c.cMM : ℝ)) * fM (q j - q k) y +
        ((c.cN + c.cMN + c.cNN : ℝ)) * fN (q j - q k) y) +
      (∑ j ∈ univ.erase k, ∑ l ∈ (univ.erase k).erase j, ∑ a, ∑ b,
        c.K a b * (fDN a (q j - q k) y * fDN b (q l - q k) y)) / 2 ≤
    Set.indicator {y | ∃ j, j ≠ k ∧ y ∈ W (q j - q k)} (fun _ => (1 : ℝ)) y := by
  classical
  rw [expand c (univ.erase k) (fun j => q j - q k) hy]
  set M := ((univ.erase k).filter fun j => y ∈ WM (q j - q k)).card with hM
  set N := ((univ.erase k).filter fun j => y ∈ W (q j - q k)).card with hN
  have eM : ∑ j ∈ univ.erase k, fM (q j - q k) y = (M : ℝ) := by simp only [fM, sum_boole, hM]
  have eN : ∑ j ∈ univ.erase k, fN (q j - q k) y = (N : ℝ) := by simp only [fN, sum_boole, hN]
  have hNM : N ≤ M := card_le_card fun j hj => by
    rw [mem_filter] at hj ⊢; exact ⟨hj.1, W_subset_WM hy hj.2⟩
  have hM1 : 1 ≤ M := by
    obtain ⟨m, hm, h⟩ := exists_mem_WM hcov k hy
    exact card_pos.2 ⟨m, by simp [hm, h]⟩
  have hMn : M ≤ n - 1 := (card_filter_le _ _).trans (by simp)
  have h := hc M (mem_Icc.2 ⟨hM1, hMn⟩) N (mem_range.2 (by omega))
  have h' : ((c.eval M N : ℚ) : ℝ) ≤ ((if N = 0 then 0 else 1 : ℚ) : ℝ) := by exact_mod_cast h
  rw [eM, eN]
  have e : ((c.eval M N : ℚ) : ℝ) = c.c0 + c.cM * (M : ℝ) + c.cN * (N : ℝ) + c.cMM * (M : ℝ) ^ 2 +
      c.cMN * ((M : ℝ) * N) + c.cNN * (N : ℝ) ^ 2 := by simp only [Quad.eval]; push_cast; ring
  rw [← e]
  refine h'.trans ?_
  by_cases h0 : N = 0
  · simp only [h0, if_true, Rat.cast_zero]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  · obtain ⟨j, hj⟩ := card_pos.1 (Nat.pos_of_ne_zero h0)
    rw [mem_filter, mem_erase] at hj
    rw [Set.indicator_of_mem (show y ∈ {y | ∃ j, j ≠ k ∧ y ∈ W (q j - q k)} from ⟨j, hj.1.1, hj.2⟩)]
    simp [h0]

/-- `h` is integrable over `R` with integral `m`. -/
def HasI (R : Set PQ) (h : PQ → ℝ) (m : ℝ) : Prop := IntegrableOn h R ∧ ∫ y in R, h y = m

namespace HasI
variable {R : Set PQ}
theorem const (hR : R ⊆ Hex) (c : ℝ) : HasI R (fun _ => c) (c * volume.real R) :=
  ⟨integrableOn_const (PartA2.ne_top_of_subset hR), by rw [setIntegral_const, smul_eq_mul, mul_comm]⟩
theorem add {F G : PQ → ℝ} {m m' : ℝ} (h : HasI R F m) (h' : HasI R G m') : HasI R (fun y => F y + G y) (m + m') :=
  ⟨h.1.add h'.1, by rw [integral_add h.1 h'.1, h.2, h'.2]⟩
theorem mul {F : PQ → ℝ} {m : ℝ} (c : ℝ) (h : HasI R F m) : HasI R (fun y => c * F y) (c * m) :=
  ⟨h.1.const_mul c, by rw [integral_const_mul, h.2]⟩
theorem div {F : PQ → ℝ} {m : ℝ} (c : ℝ) (h : HasI R F m) : HasI R (fun y => F y / c) (m / c) := by
  simpa only [div_eq_inv_mul] using h.mul c⁻¹
theorem sum {ι : Type*} (s : Finset ι) {F : ι → PQ → ℝ} {m : ι → ℝ} (h : ∀ i ∈ s, HasI R (F i) (m i)) :
    HasI R (fun y => ∑ i ∈ s, F i y) (∑ i ∈ s, m i) :=
  ⟨integrable_finsetSum s fun i hi => (h i hi).1, by
    rw [integral_finsetSum s fun i hi => (h i hi).1]
    exact sum_congr rfl fun i hi => (h i hi).2⟩
end HasI

/-- The bound for one point `k` in one position. -/
theorem one_position {n : ℕ} {p : Fin n → PQ}
    (hcov : ∀ y : PQ, ∃ k, ∀ i j : ℤ, 1 ≤ nsq (y - p k - latPt i j)) (k : Fin n)
    (L : ℕ) (b : ℕ → ℝ) (q : ℕ → Quad) (hb0 : 1 ≤ b 0) (hb : Monotone b) (hq : ∀ l < L, (q l).Valid n) :
    Cterm L b q + ∑ j ∈ univ.erase k, ∑ l ∈ range L,
        (((q l).cM + (q l).cMM : ℝ) * (∫ y in Band b l, fM (p j - p k) y) +
          ((q l).cN + (q l).cMN + (q l).cNN : ℝ) * ∫ y in Band b l, fN (p j - p k) y) +
      (∑ j ∈ univ.erase k, ∑ m ∈ (univ.erase k).erase j, ∑ l ∈ range L, ∑ i, ∑ i',
        (q l).K i i' * Pr (fDN i) (fDN i') (Band b l) (p j - p k) (p m - p k)) / 2 ≤
    2 - volume.real {y | y ∈ Hex ∧ ∀ j, j ≠ k → y ∉ W (p j - p k)} := by
  set U : Set PQ := {y | ∃ j, j ≠ k ∧ y ∈ W (p j - p k)} with hU
  have hUm : MeasurableSet U := by
    have : U = ⋃ j, ⋃ (_ : j ≠ k), W (p j - p k) := by ext y; simp [hU]
    rw [this]
    exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => PartA2.measurableSet_W _
  have hmiss : {y | y ∈ Hex ∧ ∀ j, j ≠ k → y ∉ W (p j - p k)} = Hex \ (Hex ∩ U) := by
    ext y; simp [hU]
  rw [hmiss, measureReal_sdiff Set.inter_subset_left (PartA2.measurableSet_Hex.inter hUm)
    PartA2.volume_Hex_ne_top, PartA2.volume_real_Hex, sub_sub_cancel]
  have hge : ∀ l, ∀ y ∈ Band b l, 1 ≤ nsq y := fun l y hy => hb0.trans ((hb (Nat.zero_le l)).trans hy.2.1)
  have hband : ∀ l ∈ range L,
      ((q l).c0 : ℝ) * volume.real (Band b l) + ∑ j ∈ univ.erase k,
        (((q l).cM + (q l).cMM : ℝ) * (∫ y in Band b l, fM (p j - p k) y) +
          ((q l).cN + (q l).cMN + (q l).cNN : ℝ) * ∫ y in Band b l, fN (p j - p k) y) +
      (∑ j ∈ univ.erase k, ∑ m ∈ (univ.erase k).erase j, ∑ i, ∑ i',
        (q l).K i i' * Pr (fDN i) (fDN i') (Band b l) (p j - p k) (p m - p k)) / 2 ≤
      volume.real (Band b l ∩ U) := by
    intro l hl
    have hR := Band_subset b l
    have H := ((HasI.const hR ((q l).c0 : ℝ)).add (HasI.sum (univ.erase k) fun j _ =>
        (HasI.mul ((q l).cM + (q l).cMM : ℝ) ⟨good_fM.integrableOn hR (p j - p k), rfl⟩).add
          (HasI.mul ((q l).cN + (q l).cMN + (q l).cNN : ℝ) ⟨good_fN.integrableOn hR (p j - p k), rfl⟩))).add
      (HasI.div 2 (HasI.sum (univ.erase k) fun j _ => HasI.sum ((univ.erase k).erase j) fun m _ =>
        HasI.sum univ fun i _ => HasI.sum univ fun i' _ => HasI.mul ((q l).K i i')
          ⟨(good_fDN i).integrableOn_mul (good_fDN i') hR (p j - p k) (p m - p k), rfl⟩))
    unfold Pr
    rw [← H.2]
    have hi : IntegrableOn (U.indicator fun _ => (1 : ℝ)) (Band b l) :=
      IntegrableOn.indicator (integrableOn_const (PartA2.ne_top_of_subset hR)) hUm
    refine (setIntegral_mono_on H.1 hi (measurableSet_Band b l) fun y hy =>
      pointwise hcov k (q l) (hq l (mem_range.1 hl)) (hge l y hy)).trans ?_
    rw [setIntegral_indicator hUm, setIntegral_const, smul_eq_mul, mul_one]
  have hvol : volume.real Disk + ∑ l ∈ range L, volume.real (Band b l ∩ U) ≤ volume.real (Hex ∩ U) := by
    have hdis : Set.PairwiseDisjoint (↑(range L)) fun l => Band b l ∩ U := by
      have key : ∀ l m, l < m → Disjoint (Band b l ∩ U) (Band b m ∩ U) := fun l m hlm =>
        Set.disjoint_left.2 fun y h h' => absurd (h.1.2.2.trans_le (hb hlm)) (not_lt.2 h'.1.2.1)
      intro l _ m _ hlm
      rcases lt_or_gt_of_ne hlm with h | h
      · exact key l m h
      · exact (key m l h).symm
    have hsub : (⋃ l ∈ range L, Band b l ∩ U) ⊆ Hex ∩ U :=
      Set.iUnion₂_subset fun l _ y h => ⟨h.1.1, h.2⟩
    have hDU : Disk ⊆ Hex ∩ U := fun y hy => ⟨Disk_subset_Hex hy, PartA2.exists_mem_W hcov k hy⟩
    have hfin : volume (Hex ∩ U) ≠ ⊤ := PartA2.ne_top_of_subset Set.inter_subset_left
    have hm : ∀ l ∈ range L, MeasurableSet (Band b l ∩ U) := fun l _ => (measurableSet_Band b l).inter hUm
    rw [← measureReal_biUnion_finset hdis hm fun l _ =>
        PartA2.ne_top_of_subset (Set.inter_subset_left.trans (Band_subset b l)),
      ← measureReal_union _ (Finset.measurableSet_biUnion _ hm) (measure_ne_top_of_subset hDU hfin)
        (measure_ne_top_of_subset hsub hfin)]
    · exact measureReal_mono (Set.union_subset hDU hsub) hfin
    · refine Set.disjoint_left.2 fun y h h' => ?_
      obtain ⟨l, _, h2⟩ := Set.mem_iUnion₂.1 h'
      exact absurd (show nsq y < 1 from h) (not_lt.2 (hge l y h2.1))
  have hs := sum_le_sum hband
  rw [sum_add_distrib, sum_add_distrib, ← sum_div] at hs
  have e1 : ∑ j ∈ univ.erase k, ∑ m ∈ (univ.erase k).erase j, ∑ l ∈ range L, ∑ i, ∑ i',
        (q l).K i i' * Pr (fDN i) (fDN i') (Band b l) (p j - p k) (p m - p k) =
      ∑ l ∈ range L, ∑ j ∈ univ.erase k, ∑ m ∈ (univ.erase k).erase j, ∑ i, ∑ i',
        (q l).K i i' * Pr (fDN i) (fDN i') (Band b l) (p j - p k) (p m - p k) := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_comm
  rw [e1, sum_comm (s := univ.erase k) (t := range L), Cterm]
  linarith

/-- **The averaged inequality.** `φ k j` is any polar angle of `p j - p k`. -/
theorem averaged {n : ℕ} (hn : 2 ≤ n) (p : Fin n → PQ) (L : ℕ) (b : ℕ → ℝ) (q : ℕ → Quad)
    (hb0 : 1 ≤ b 0) (hb : Monotone b) (hq : ∀ l < L, (q l).Valid n)
    (φ : Fin n → Fin n → ℝ) (hφ : ∀ k j, p j - p k = circ √(nsq (p j - p k)) (φ k j))
    (hno : ¬ ∃ (α : ℝ) (u : PQ), ∀ k, ∃ i j : ℤ, nsq (rot α (p k) - u - latPt i j) < 1) :
    ∑ k, (Cterm L b q + ∑ j ∈ univ.erase k, Sterm L b q √(nsq (p j - p k)) +
      (∑ j ∈ univ.erase k, ∑ l ∈ (univ.erase k).erase j,
        Vterm L b q √(nsq (p j - p k)) √(nsq (p l - p k)) (φ k l - φ k j)) / 2) ≤ 2 * (n - 1) := by
  have H := HasAvg.sum univ fun k (_ : k ∈ univ) =>
    ((HasAvg.const (Cterm L b q)).add (HasAvg.sum (univ.erase k) fun j _ => HasAvg.sum (range L) fun l _ =>
        (HasAvg.mul ((q l).cM + (q l).cMM : ℝ)
          (hasAvg_one good_fM (Band_subset b l) √(nsq (p j - p k)) (φ k j))).add
        (HasAvg.mul ((q l).cN + (q l).cMN + (q l).cNN : ℝ)
          (hasAvg_one good_fN (Band_subset b l) √(nsq (p j - p k)) (φ k j))))).add
      (HasAvg.div 2 (HasAvg.sum (univ.erase k) fun j _ => HasAvg.sum ((univ.erase k).erase j) fun m _ =>
        HasAvg.sum (range L) fun l _ => HasAvg.sum univ fun i _ => HasAvg.sum univ fun i' _ =>
          HasAvg.mul ((q l).K i i') (hasAvg_Pr (good_fDN i) (good_fDN i') (Band_subset b l)
            √(nsq (p j - p k)) √(nsq (p m - p k)) (φ k j) (φ k m))))
  refine H.le fun α => ?_
  have hcov : ∀ y : PQ, ∃ k, ∀ i j : ℤ, 1 ≤ nsq (y - rot α (p k) - latPt i j) := by
    intro y
    by_contra hcon
    push Not at hcon
    refine hno ⟨α, y, fun k => ?_⟩
    obtain ⟨a, b, hab⟩ := hcon k
    refine ⟨-a, -b, ?_⟩
    rw [PartA2.latPt_neg, ← PartA2.nsq_neg,
      show -(rot α (p k) - y - -latPt a b) = y - rot α (p k) - latPt a b by abel]
    exact hab
  have hrot : ∀ k j, rot α (p j) - rot α (p k) = circ √(nsq (p j - p k)) (α + φ k j) := fun k j => by
    rw [← PartA2.rot_sub, ← rot_circ, ← hφ]
  have h1 := sum_le_sum fun k (_ : k ∈ univ) =>
    one_position (p := fun k => rot α (p k)) hcov k L b q hb0 hb hq
  have h2 := PartA1.two_le_sum_missed (by omega : 0 < n) (fun k => rot α (p k))
  simp only [hrot] at h1 h2
  refine h1.trans ?_
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

/-! ### Symmetries of the pair term -/

/-- the reflection in the first axis -/
def refl1 (y : PQ) : PQ := (y.1, -y.2)

theorem mp_refl1 : MeasurePreserving refl1 volume volume :=
  (MeasurePreserving.id (volume : Measure ℝ)).prod
    (⟨measurable_neg, by simpa using Real.map_volume_mul_left (a := -1) (by norm_num)⟩ :
      MeasurePreserving (fun x : ℝ => -x) volume volume)

theorem nsq_refl1 (y : PQ) : nsq (refl1 y) = nsq y := by simp [nsq, refl1]
theorem ip_refl1 (y z : PQ) : ip (refl1 y) (refl1 z) = ip y z := by simp [ip, refl1]
theorem refl1_add_lat (x : PQ) (i j : ℤ) : refl1 x + latPt i j = refl1 (x + latPt (i + j) (-j)) := by
  ext <;> simp [refl1, latPt] <;> ring
theorem refl1_lat (i j : ℤ) : latPt i j = refl1 (latPt (i + j) (-j)) := by
  ext <;> simp [refl1, latPt] <;> ring

theorem forall_flip (P : ℤ → ℤ → Prop) : (∀ i j, P (i + j) (-j)) ↔ ∀ i j, P i j :=
  ⟨fun h i j => by simpa using h (i + j) (-j), fun h i j => h _ _⟩

theorem mem_W_refl1 (x y : PQ) : refl1 y ∈ W (refl1 x) ↔ y ∈ W x := by
  simp only [W, Set.mem_ofPred_eq, refl1_add_lat, ip_refl1, nsq_refl1]
  exact forall_flip fun i j => 2 * ip y (x + latPt i j) < nsq (x + latPt i j)

theorem mem_WM_refl1 (x y : PQ) : refl1 y ∈ WM (refl1 x) ↔ y ∈ WM x := by
  simp only [WM, Set.mem_ofPred_eq, refl1_add_lat, ip_refl1, nsq_refl1]
  exact forall_flip fun i j => 2 * ip y (x + latPt i j) ≤ √(nsq y) * nsq (x + latPt i j)

theorem mem_Hex_refl1 (y : PQ) : refl1 y ∈ Hex ↔ y ∈ Hex := by
  simp only [Hex, Set.mem_ofPred_eq]
  rw [← forall_flip fun i j => 2 * ip y (latPt i j) ≤ nsq (latPt i j)]
  refine forall₂_congr fun i j => ?_
  rw [refl1_lat i j, ip_refl1, nsq_refl1]

theorem fDN_refl1 (i : Fin 2) (x y : PQ) : fDN i (refl1 x) (refl1 y) = fDN i x y := by
  have h1 : fM (refl1 x) (refl1 y) = fM x y := by
    by_cases h : y ∈ WM x <;> simp [fM, mem_WM_refl1, h]
  have h2 : fN (refl1 x) (refl1 y) = fN x y := by
    by_cases h : y ∈ W x <;> simp [fN, mem_W_refl1, h]
  simp only [fDN, h1, h2]

theorem circ_neg (r α : ℝ) : circ r (-α) = refl1 (circ r α) := by
  ext <;> simp [circ, refl1, neg_div]

theorem Pr_refl1 (i j : Fin 2) (b : ℕ → ℝ) (l : ℕ) (x x' : PQ) :
    Pr (fDN i) (fDN j) (Band b l) (refl1 x) (refl1 x') = Pr (fDN i) (fDN j) (Band b l) x x' := by
  have hB : refl1 ⁻¹' Band b l = Band b l := by
    ext y; simp only [Band, Set.mem_preimage, Set.mem_ofPred_eq, mem_Hex_refl1, nsq_refl1]
  have hm : Measurable fun y => fDN i (refl1 x) y * fDN j (refl1 x') y :=
    ((good_fDN i).meas.comp measurable_prodMk_left).mul ((good_fDN j).meas.comp measurable_prodMk_left)
  unfold Pr
  rw [← mp_refl1.map_eq, setIntegral_map (measurableSet_Band b l) hm.aestronglyMeasurable
    mp_refl1.measurable.aemeasurable, hB, mp_refl1.map_eq]
  simp only [fDN_refl1]

theorem mean2_eq (f g : PQ → PQ → ℝ) (R : Set PQ) (r s θ : ℝ) :
    mean2 f g R r s θ = (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), Pr f g R (circ r α) (circ s (α + θ)) := rfl

theorem mean2_neg (i j : Fin 2) (b : ℕ → ℝ) (l : ℕ) (r s θ : ℝ) :
    mean2 (fDN i) (fDN j) (Band b l) r s (-θ) = mean2 (fDN i) (fDN j) (Band b l) r s θ := by
  rw [mean2_eq, mean2_eq]
  congr 1
  have h := integral_period_neg (Pr_periodic (fDN i) (fDN j) (Band b l) r s 0 (-θ))
  simp only [add_zero] at h
  rw [← h]
  simp only [← neg_add, circ_neg, Pr_refl1]

theorem mean2_swap (f g : PQ → PQ → ℝ) (R : Set PQ) (r s θ : ℝ) : mean2 f g R s r θ = mean2 g f R r s (-θ) := by
  rw [mean2_eq, mean2_eq]
  congr 1
  have h := integral_period (Pr_periodic g f R r s 0 (-θ)) θ
  simp only [add_zero, add_neg_cancel_right] at h
  rw [← h]
  simp only [Pr, mul_comm]

theorem Vterm_neg (L : ℕ) (b : ℕ → ℝ) (q : ℕ → Quad) (r s θ : ℝ) : Vterm L b q r s (-θ) = Vterm L b q r s θ := by
  simp only [Vterm, mean2_neg]

theorem K_comm (q : Quad) (i j : Fin 2) : q.K i j = q.K j i := by
  unfold Quad.K; split_ifs <;> rfl

theorem Vterm_swap (L : ℕ) (b : ℕ → ℝ) (q : ℕ → Quad) (r s θ : ℝ) : Vterm L b q s r θ = Vterm L b q r s θ := by
  unfold Vterm
  refine sum_congr rfl fun l _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mean2_swap, mean2_neg, K_comm]

theorem Vterm_add_period (L : ℕ) (b : ℕ → ℝ) (q : ℕ → Quad) (r s θ : ℝ) (k : ℤ) :
    Vterm L b q r s (θ + k * (2 * Real.pi)) = Vterm L b q r s θ := by
  simp only [Vterm, mean2, ← add_assoc, (PartA2.circ_periodic s).int_mul k _]

/-- The pair term depends on the cosine of the angle only. -/
theorem Vterm_arccos (L : ℕ) (b : ℕ → ℝ) (q : ℕ → Quad) (r s θ : ℝ) :
    Vterm L b q r s θ = Vterm L b q r s (Real.arccos (Real.cos θ)) := by
  have h : Real.cos (Real.arccos (Real.cos θ)) = Real.cos θ :=
    Real.cos_arccos (Real.neg_one_le_cos θ) (Real.cos_le_one θ)
  obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.1 h
  · rw [show θ = Real.arccos (Real.cos θ) + k * (2 * Real.pi) by linarith, Vterm_add_period,
      ← show θ = Real.arccos (Real.cos θ) + k * (2 * Real.pi) by linarith]
  · rw [show θ = -Real.arccos (Real.cos θ) + k * (2 * Real.pi) by linarith, Vterm_add_period, Vterm_neg,
      ← show θ = -Real.arccos (Real.cos θ) + k * (2 * Real.pi) by linarith]

end SigmaFifteen

