import Solutions.Sigma15.Avg
import Solutions.Sigma15.Disks
import Mathlib.Probability.ConditionalProbability
/-!
# Part C: the digits of a partner, from the ends of its arcs

`Ω` is a region `R` of the hexagon with the normalized area. Ends in units of a cell of the rotation (`n` cells a turn).
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Arcs
open MeasureTheory SigmaFourteen Finset Tile Ends Disks

/-! ### Abstract: one end, one arc -/
section
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Measurable and bounded. -/
structure BM (f : ℝ → Ω → ℝ) : Prop where
  meas : Measurable (Function.uncurry f)
  bd : ∃ C : ℝ, ∀ t ω, |f t ω| ≤ C

/-- the unit interval -/
abbrev I01 : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)

theorem BM.integrable {f : ℝ → Ω → ℝ} (hf : BM f) (n : ℕ) (x : ℝ) :
    Integrable (fun z : Ω × ℝ => f ((x + z.2) / n) z.1) (μ.prod I01) := by
  obtain ⟨C, hC⟩ := hf.bd
  have hm : Measurable fun z : Ω × ℝ => f ((x + z.2) / n) z.1 :=
    hf.meas.comp (((measurable_snd.const_add x).div_const _).prodMk measurable_fst)
  exact (integrable_const C).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun z => hC _ _)

theorem BM.dig_prod {f : ℝ → Ω → ℝ} (hf : BM f) (n : ℕ) (x : ℝ) :
    dig μ n f x = ∫ z, f ((x + z.2) / n) z.1 ∂(μ.prod I01) := by
  rw [integral_prod_symm _ (hf.integrable μ n x), dig, intervalIntegral.integral_of_le zero_le_one]

theorem BM.dig_fub {f : ℝ → Ω → ℝ} (hf : BM f) (n : ℕ) (x : ℝ) :
    dig μ n f x = ∫ ω, (∫ τ in (0 : ℝ)..1, f ((x + τ) / n) ω) ∂μ := by
  rw [hf.dig_prod μ, integral_prod _ (hf.integrable μ n x)]
  simp only [intervalIntegral.integral_of_le zero_le_one]

omit [IsProbabilityMeasure μ] in
theorem ae_affine {n : ℕ} (hn : 0 < n) (x : ℝ) {p : ℝ → Prop} (h : ∀ᵐ t : ℝ, p t) : ∀ᵐ τ : ℝ, p ((x + τ) / n) := by
  have hn' : ((n : ℝ)⁻¹) ≠ 0 := by positivity
  have q1 : Measure.QuasiMeasurePreserving (fun τ : ℝ => x + τ) volume volume := (measurePreserving_add_left volume x).quasiMeasurePreserving
  have q2 : Measure.QuasiMeasurePreserving (fun τ : ℝ => (n : ℝ)⁻¹ * τ) volume volume := by
    refine ⟨measurable_const_mul _, ?_⟩
    rw [Real.map_volume_mul_left hn']
    exact Measure.smul_absolutelyContinuous
  have := (q2.comp q1).ae h
  filter_upwards [this] with τ hτ
  simpa [div_eq_inv_mul] using hτ

theorem dig_congr {f g : ℝ → Ω → ℝ} (hf : BM f) (hg : BM g) {n : ℕ} (hn : 0 < n) (x : ℝ) (h : ∀ᵐ ω ∂μ, ∀ᵐ t : ℝ, f t ω = g t ω) :
    dig μ n f x = dig μ n g x := by
  rw [hf.dig_fub μ, hg.dig_fub μ]
  refine integral_congr_ae ?_
  filter_upwards [h] with ω hω
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_affine hn x hω] with τ hτ _ using hτ

omit [IsProbabilityMeasure μ] [MeasurableSpace Ω] in
theorem arcInd_mem (n : ℕ) (s e t : ℝ) : |arcInd n s e t| ≤ 1 := by unfold arcInd; split_ifs <;> simp

theorem bm_const (c : ℝ) : BM fun (_ : ℝ) (_ : Ω) => c := ⟨measurable_const, |c|, fun _ _ => le_rfl⟩
theorem BM.add {f g : ℝ → Ω → ℝ} (hf : BM f) (hg : BM g) : BM fun t ω => f t ω + g t ω := by
  obtain ⟨C, hC⟩ := hf.bd
  obtain ⟨D, hD⟩ := hg.bd
  exact ⟨hf.meas.add hg.meas, C + D, fun t ω => (abs_add_le _ _).trans (add_le_add (hC _ _) (hD _ _))⟩
theorem BM.sub {f g : ℝ → Ω → ℝ} (hf : BM f) (hg : BM g) : BM fun t ω => f t ω - g t ω := by
  obtain ⟨C, hC⟩ := hf.bd
  obtain ⟨D, hD⟩ := hg.bd
  exact ⟨hf.meas.sub hg.meas, C + D, fun t ω => (abs_sub _ _).trans (add_le_add (hC _ _) (hD _ _))⟩
theorem BM.sum {ι : Type*} (S : Finset ι) {f : ι → ℝ → Ω → ℝ} (hf : ∀ i ∈ S, BM (f i)) : BM fun t ω => ∑ i ∈ S, f i t ω := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using bm_const (Ω := Ω) 0
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem bm_arc (n : ℕ) {s e : Ω → ℝ} (hs : Measurable s) (he : Measurable e) : BM fun t ω => arcInd n (s ω) (e ω) (n * t) := by
  classical
  refine ⟨?_, 1, fun _ _ => arcInd_mem _ _ _ _⟩
  have hS : MeasurableSet {z : ℝ × Ω | ∃ m : ℤ, s z.2 ≤ n * z.1 + m * n ∧ n * z.1 + m * n ≤ e z.2} := by
    rw [Set.ofPred_exists]
    refine MeasurableSet.iUnion fun m => ?_
    have h1 : Measurable fun z : ℝ × Ω => (n : ℝ) * z.1 + m * n := (measurable_fst.const_mul _).add_const _
    exact (measurableSet_le (hs.comp measurable_snd) h1).inter (measurableSet_le h1 (he.comp measurable_snd))
  exact Measurable.ite hS (measurable_const (a := (1 : ℝ))) (measurable_const (a := (0 : ℝ)))

theorem dig_add {f g : ℝ → Ω → ℝ} (hf : BM f) (hg : BM g) (n : ℕ) (x : ℝ) :
    dig μ n (fun t ω => f t ω + g t ω) x = dig μ n f x + dig μ n g x := by
  rw [(hf.add hg).dig_prod μ, hf.dig_prod μ, hg.dig_prod μ, integral_add (hf.integrable μ n x) (hg.integrable μ n x)]
theorem dig_sub {f g : ℝ → Ω → ℝ} (hf : BM f) (hg : BM g) (n : ℕ) (x : ℝ) :
    dig μ n (fun t ω => f t ω - g t ω) x = dig μ n f x - dig μ n g x := by
  rw [(hf.sub hg).dig_prod μ, hf.dig_prod μ, hg.dig_prod μ, integral_sub (hf.integrable μ n x) (hg.integrable μ n x)]
theorem dig_sum {ι : Type*} (S : Finset ι) {f : ι → ℝ → Ω → ℝ} (hf : ∀ i ∈ S, BM (f i)) (n : ℕ) (x : ℝ) :
    dig μ n (fun t ω => ∑ i ∈ S, f i t ω) x = ∑ i ∈ S, dig μ n (f i) x := by
  rw [(BM.sum S hf).dig_prod μ, integral_finsetSum S fun i hi => (hf i hi).integrable μ n x]
  exact Finset.sum_congr rfl fun i hi => ((hf i hi).dig_prod μ n x).symm
theorem dig_one (n : ℕ) (x : ℝ) : dig μ n (fun _ _ => 1) x = 1 := by simp [dig]

theorem H_mem (u : ℝ) : |H u| ≤ 1 := by
  unfold H
  rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (min_le_left _ _)
theorem continuous_H : Continuous H := continuous_const.max (continuous_const.min continuous_id)
theorem integrable_H {z : Ω → ℝ} (hz : Measurable z) (x : ℝ) : Integrable (fun ω => H (z ω - x)) μ :=
  (integrable_const (1 : ℝ)).mono' (continuous_H.measurable.comp (hz.sub_const x)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => H_mem _)

/-- the digit of an end -/
def dgt (z : Ω → ℝ) (i : ℤ) : ℝ := ∫ ω, H (z ω - i) ∂μ

/-- the string of an arc -/
def arcStr (n M : ℕ) (s e : Ω → ℝ) (i : ℤ) : ℝ := turns n M (fun i => dgt μ e i - dgt μ s i) i

theorem dig_arc {n M : ℕ} (hn : 0 < n) {s e : Ω → ℝ} (hs : Measurable s) (he : Measurable e) (hse : ∀ᵐ ω ∂μ, s ω ≤ e ω)
    (hen : ∀ᵐ ω ∂μ, e ω ≤ s ω + n) (hsM : ∀ᵐ ω ∂μ, |s ω| + n ≤ M * n) (heM : ∀ᵐ ω ∂μ, |e ω| + n ≤ M * n) (i : ℤ) :
    dig μ n (fun t ω => arcInd n (s ω) (e ω) (n * t)) i = arcStr μ n M s e i := by
  rw [(bm_arc n hs he).dig_fub μ]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h1 : ∀ᵐ ω ∂μ, ∫ τ in (0 : ℝ)..1, arcInd n (s ω) (e ω) (n * (((i : ℝ) + τ) / n)) =
      ∑ m ∈ Finset.Icc (-(M : ℤ)) M, (H (e ω - (i % n + m * n : ℤ)) - H (s ω - (i % n + m * n : ℤ))) := by
    filter_upwards [hse, hen, hsM, heM] with ω a b c d
    have := arc_digit hn a b c d i
    simp only [mul_div_cancel₀ _ hn']
    exact this
  have h2 : ∀ m ∈ Finset.Icc (-(M : ℤ)) M,
      Integrable (fun ω => H (e ω - (i % n + m * n : ℤ)) - H (s ω - (i % n + m * n : ℤ))) μ :=
    fun m _ => (integrable_H μ he _).sub (integrable_H μ hs _)
  rw [integral_congr_ae h1, integral_finsetSum _ h2]
  unfold arcStr turns dgt
  exact Finset.sum_congr rfl fun m _ => integral_sub (integrable_H μ he _) (integrable_H μ hs _)

/-- partial sums of an end whose positions lie in `[lo, hi]`: chord errors and `κ`, only at the grid angles inside -/
def edl (lo hi κ : ℝ) (χ : ℤ → ℝ) (i : ℤ) : ℝ := if lo < i + 1 ∧ (i : ℝ) + 1 < hi then χ (i + 1) + κ else 0
/-- the rest of an end, released in the digit `j` -/
def ers (j : ℤ) (κ₁ : ℝ) (i : ℤ) : ℝ := if i = j then κ₁ else 0

/-- **One end between two distances.** `z₀`, `z₁` at the ends of the cell of distances, `z` in between. -/
theorem end_dec {z z₀ z₁ : Ω → ℝ} (hz : Measurable z) (h₀ : Measurable z₀) (h₁ : Measurable z₁) {p κ κ₁ lo hi : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hd : ∀ᵐ ω ∂μ, |z ω - ((1 - p) * z₀ ω + p * z₁ ω)| ≤ κ)
    (hm : |∫ ω, (z ω - ((1 - p) * z₀ ω + p * z₁ ω)) ∂μ| ≤ κ₁)
    (hr : ∀ᵐ ω ∂μ, z ω ∈ Set.Icc lo hi ∧ z₀ ω ∈ Set.Icc lo hi ∧ z₁ ω ∈ Set.Icc lo hi) {χ : ℤ → ℝ}
    (hχ : ∀ x : ℤ, ∫ ω, chord (z₀ ω - x) (z₁ ω - x) p ∂μ ≤ χ x) {j : ℤ} (hj : lo < j + 1) (hj' : (j : ℝ) < hi) :
    ∃ E ρ : ℤ → ℝ, ∀ i : ℤ, dgt μ z i = ((1 - p) * dgt μ z₀ i + p * dgt μ z₁ i) + (E i - E (i - 1)) + ρ i ∧
      |E i| ≤ edl lo hi κ χ i ∧ |ρ i| ≤ ers j κ₁ i := by
  classical
  -- off a null set
  obtain ⟨T, hT, hTm, hT0⟩ := exists_measurable_superset_of_null (ae_iff.1 (hd.and hr))
  have good : ∀ ω, ω ∉ T → |z ω - ((1 - p) * z₀ ω + p * z₁ ω)| ≤ κ ∧
      z ω ∈ Set.Icc lo hi ∧ z₀ ω ∈ Set.Icc lo hi ∧ z₁ ω ∈ Set.Icc lo hi := fun ω h => by
    by_contra h'
    exact h (hT h')
  have aeT : ∀ᵐ ω ∂μ, ω ∉ T := measure_eq_zero_iff_ae_notMem.1 hT0
  obtain ⟨ω₀, hω₀⟩ := aeT.exists
  have g0 := good ω₀ hω₀
  have hκ : 0 ≤ κ := (abs_nonneg _).trans g0.1
  have hc : z ω₀ ∈ Set.Icc lo hi := g0.2.1
  obtain ⟨c, rfl⟩ : ∃ c, c = z ω₀ := ⟨_, rfl⟩
  let cut : (Ω → ℝ) → Ω → ℝ := fun u ω => if ω ∈ T then z ω₀ else u ω
  have cm : ∀ {u : Ω → ℝ}, Measurable u → Measurable (cut u) := fun hu => Measurable.ite hTm measurable_const hu
  have ce : ∀ u : Ω → ℝ, ∀ᵐ ω ∂μ, cut u ω = u ω := fun u => by
    filter_upwards [aeT] with ω h using if_neg h
  have cd : ∀ (u : Ω → ℝ) (i : ℤ), ∫ ω, H (cut u ω - i) ∂μ = dgt μ u i := fun u i =>
    integral_congr_ae (by filter_upwards [ce u] with ω h; simp only [h])
  have r : ∀ ω, cut z ω ∈ Set.Icc lo hi ∧ cut z₀ ω ∈ Set.Icc lo hi ∧ cut z₁ ω ∈ Set.Icc lo hi := fun ω => by
    by_cases h : ω ∈ T
    · simp only [cut, if_pos h]; exact ⟨hc, hc, hc⟩
    · simp only [cut, if_neg h]; exact (good ω h).2
  have ri : ∀ ω, (1 - p) * cut z₀ ω + p * cut z₁ ω ∈ Set.Icc lo hi := fun ω => by
    obtain ⟨_, ⟨a, b⟩, a', b'⟩ := r ω
    obtain ⟨p0, p1⟩ := hp
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left a (sub_nonneg.2 p1), mul_le_mul_of_nonneg_left a' p0]
    · nlinarith [mul_le_mul_of_nonneg_left b (sub_nonneg.2 p1), mul_le_mul_of_nonneg_left b' p0]
  have dd : ∀ ω, |cut z ω - ((1 - p) * cut z₀ ω + p * cut z₁ ω)| ≤ κ := fun ω => by
    by_cases h : ω ∈ T
    · simp only [cut, if_pos h]
      rw [show z ω₀ - ((1 - p) * z ω₀ + p * z ω₀) = 0 by ring, abs_zero]; exact hκ
    · simp only [cut, if_neg h]; exact (good ω h).1
  have mm : |∫ ω, (cut z ω - ((1 - p) * cut z₀ ω + p * cut z₁ ω)) ∂μ| ≤ κ₁ := by
    refine le_of_eq_of_le (congrArg _ (integral_congr_ae ?_)) hm
    filter_upwards [aeT] with ω h
    simp only [cut, if_neg h]
  have xx : ∀ x : ℤ, ∫ ω, chord (cut z₀ ω - x) (cut z₁ ω - x) p ∂μ ≤ χ x := fun x => by
    refine le_of_eq_of_le (integral_congr_ae ?_) (hχ x)
    filter_upwards [aeT] with ω h
    simp only [cut, if_neg h]
  obtain ⟨E, ρ, h1⟩ := perturb μ (cm hz) (((cm h₀).const_mul (1 - p)).add ((cm h₁).const_mul p)) dd mm (fun ω => (r ω).1) ri hj hj'
  obtain ⟨E', h2⟩ := chord_dec μ (cm h₀) (cm h₁) hp (fun ω => (r ω).2.1) (fun ω => (r ω).2.2) xx
  refine ⟨fun i => E i + E' i, ρ, fun i => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := h1 i
  obtain ⟨b1, b2, b3⟩ := h2 i
  refine ⟨?_, ?_, ?_⟩
  · rw [← cd z, ← cd z₀, ← cd z₁]
    linear_combination a1 + b1
  · unfold edl
    split_ifs with h
    · exact (abs_add_le _ _).trans (by linarith)
    · show |E i + E' i| ≤ 0
      rw [a3 h, b3 h]; simp
  · unfold ers
    split_ifs with h
    · exact a4
    · rw [a5 h]; simp

/-- **One arc between two distances**, from the data of its two ends (`s` start, `e` end). -/
theorem arc_dec {n M : ℕ} (hn : 0 < n) {s s₀ s₁ e e₀ e₁ : Ω → ℝ} {p lo hi lo' hi' κ κ₁ κ' κ₁' : ℝ} {χ χ' : ℤ → ℝ} {j j' : ℤ}
    (hs : ∃ E ρ : ℤ → ℝ, ∀ i : ℤ, dgt μ s i = ((1 - p) * dgt μ s₀ i + p * dgt μ s₁ i) + (E i - E (i - 1)) + ρ i ∧
      |E i| ≤ edl lo hi κ χ i ∧ |ρ i| ≤ ers j κ₁ i)
    (he : ∃ E ρ : ℤ → ℝ, ∀ i : ℤ, dgt μ e i = ((1 - p) * dgt μ e₀ i + p * dgt μ e₁ i) + (E i - E (i - 1)) + ρ i ∧
      |E i| ≤ edl lo' hi' κ' χ' i ∧ |ρ i| ≤ ers j' κ₁' i)
    (h1 : -(((M : ℝ) - 1) * n) ≤ lo) (h2 : hi ≤ ((M : ℝ) - 1) * n) (h1' : -(((M : ℝ) - 1) * n) ≤ lo') (h2' : hi' ≤ ((M : ℝ) - 1) * n) :
    Dec n (arcStr μ n M s e) (fun i => (1 - p) * arcStr μ n M s₀ e₀ i + p * arcStr μ n M s₁ e₁ i)
      (turns n M fun i => edl lo hi κ χ i + edl lo' hi' κ' χ' i) (turns n M fun i => ers j κ₁ i + ers j' κ₁' i) := by
  obtain ⟨E, ρ, hE⟩ := hs
  obtain ⟨E', ρ', hE'⟩ := he
  have e0 : ∀ {lo hi κ : ℝ} {χ : ℤ → ℝ} {E : ℤ → ℝ}, (∀ i, |E i| ≤ edl lo hi κ χ i) → -(((M : ℝ) - 1) * n) ≤ lo → hi ≤ ((M : ℝ) - 1) * n →
      ∀ i : ℤ, (M : ℤ) * n < |i| + n → E i = 0 := by
    intro lo hi κ χ E h a b i hi'
    have h := h i
    unfold edl at h
    split_ifs at h with c
    · exfalso
      have c1 : (-((M - 1) * n) : ℤ) < i + 1 := by exact_mod_cast a.trans_lt c.1
      have c2 : (i + 1 : ℤ) < (M - 1) * n := by exact_mod_cast c.2.trans_le b
      have : |i| ≤ (M - 1) * n := abs_le.2 ⟨by linarith, by linarith⟩
      linarith
    · exact abs_nonpos_iff.1 h
  have key := turns_dec hn (M := M) (x := fun i => dgt μ e i - dgt μ s i)
    (y := fun i => ((1 - p) * dgt μ e₀ i + p * dgt μ e₁ i) - ((1 - p) * dgt μ s₀ i + p * dgt μ s₁ i))
    (E := fun i => E' i - E i) (ρ := fun i => ρ' i - ρ i)
    (dl := fun i => edl lo hi κ χ i + edl lo' hi' κ' χ' i) (rs := fun i => ers j κ₁ i + ers j' κ₁' i)
    (fun i => by rw [(hE i).1, (hE' i).1]; ring)
    (fun i => (abs_sub _ _).trans (by linarith [(hE i).2.1, (hE' i).2.1]))
    (fun i => (abs_sub _ _).trans (by linarith [(hE i).2.2, (hE' i).2.2]))
    (fun i hi => by
      rw [e0 (fun i => (hE i).2.1) h1 h2 i hi, e0 (fun i => (hE' i).2.1) h1' h2' i hi, sub_zero])
  have ey : (fun i => (1 - p) * arcStr μ n M s₀ e₀ i + p * arcStr μ n M s₁ e₁ i) =
      turns n M fun i => ((1 - p) * dgt μ e₀ i + p * dgt μ e₁ i) - ((1 - p) * dgt μ s₀ i + p * dgt μ s₁ i) := by
    funext i
    simp only [arcStr, turns, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [ey]
  exact key
end

/-! ### The arcs of the disks -/

/-- A region of directions and levels (part of a bin of a band). -/
structure Region (R : Set PQ) : Prop where
  meas : MeasurableSet R
  hex : R ⊆ Hex
  lo : ∀ y ∈ R, 1 ≤ nsq y
  hi : ∀ y ∈ R, nsq y < 4 / 3
  pos : volume R ≠ 0

theorem Region.isProbabilityMeasure {R : Set PQ} (h : Region R) : IsProbabilityMeasure (ProbabilityTheory.cond volume R) := by
  exact ProbabilityTheory.cond_isProbabilityMeasure_of_finite h.pos (PartA2.ne_top_of_subset h.hex)

/-- An arc: start and end in cells, for a disk of squared radius `σ` whose center has distance `R` and direction `φ`. -/
def st (n : ℕ) (σ R φ r : ℝ) : ℝ := n * (φ - hw σ R r) / (2 * Real.pi)
/-- see `st` -/
def en (n : ℕ) (σ R φ r : ℝ) : ℝ := n * (φ + hw σ R r) / (2 * Real.pi)

theorem cell_le {n : ℕ} (hn : 0 < n) (u t : ℝ) (m : ℤ) : n * u / (2 * Real.pi) ≤ n * t + m * n ↔ u ≤ 2 * Real.pi * t + m * (2 * Real.pi) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ Real.two_pi_pos, show (n * t + m * n) * (2 * Real.pi) = n * (2 * Real.pi * t + m * (2 * Real.pi)) by ring,
    mul_le_mul_iff_right₀ hn']
theorem le_cell {n : ℕ} (hn : 0 < n) (u t : ℝ) (m : ℤ) : n * t + m * n ≤ n * u / (2 * Real.pi) ↔ 2 * Real.pi * t + m * (2 * Real.pi) ≤ u := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ Real.two_pi_pos, show (n * t + m * n) * (2 * Real.pi) = n * (2 * Real.pi * t + m * (2 * Real.pi)) by ring,
    mul_le_mul_iff_right₀ hn']

theorem arcInd_eq_one (n : ℕ) (s e t : ℝ) : arcInd n s e t = 1 ↔ ∃ m : ℤ, s ≤ t + m * n ∧ t + m * n ≤ e := by
  unfold arcInd; split_ifs with h <;> simp [h]
theorem arcInd_eq (n : ℕ) (s e t : ℝ) [Decidable (arcInd n s e t = 1)] : arcInd n s e t = if arcInd n s e t = 1 then 1 else 0 := by
  split_ifs with h
  · exact h
  · unfold arcInd at h ⊢
    split_ifs at h ⊢ with h'
    · exact absurd rfl h
    · rfl

/-- the arc of half length `β` about `φ`, in cells -/
theorem arc_cell {n : ℕ} (hn : 0 < n) (φ β t : ℝ) :
    arcInd n (n * (φ - β) / (2 * Real.pi)) (n * (φ + β) / (2 * Real.pi)) (n * t) = 1 ↔ ∃ m : ℤ, |2 * Real.pi * t + m * (2 * Real.pi) - φ| ≤ β := by
  rw [arcInd_eq_one]
  refine exists_congr fun m => ?_
  rw [cell_le hn, le_cell hn, abs_le]
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

/-- almost every angle avoids a given point -/
theorem ae_ne {n : ℕ} (hn : 0 < n) (u : ℝ) : ∀ᵐ t : ℝ, ∀ m : ℤ, n * t + m * n ≠ u := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  refine ae_all_iff.2 fun m => ?_
  filter_upwards [Measure.ae_ne volume ((u - m * n) / n)] with t ht h
  exact ht (by rw [← h]; field_simp; ring)

/-- The indicator of a disk on the circle of radius `r`. If the circle misses the disk, `hw = 0` and the arc is a point. -/
theorem disk_arc {n : ℕ} (hn : 0 < n) {σ R r φ : ℝ} (hr : 0 < r) (hR : 0 < R) (hσ : σ ≤ R ^ 2) :
    (∀ᵐ t : ℝ, (nsq (circ r (2 * Real.pi * t) - circ R φ) ≤ σ ↔ arcInd n (st n σ R φ r) (en n σ R φ r) (n * t) = 1)) ∧
      ∀ᵐ t : ℝ, (nsq (circ r (2 * Real.pi * t) - circ R φ) < σ ↔ arcInd n (st n σ R φ r) (en n σ R φ r) (n * t) = 1) := by
  have h1 := (hw_lt hr hR hσ).1
  rcases le_or_gt (gc σ R r) 1 with hg | hg
  · refine ⟨Filter.Eventually.of_forall fun t => ?_, ?_⟩
    · rw [st, en, arc_cell hn, mem_arc_iff hr hR hσ hg]
    · filter_upwards [ae_ne hn (st n σ R φ r), ae_ne hn (en n σ R φ r)] with t a b
      rw [mem_arc_iff_lt hr hR hσ hg, arcInd_eq_one]
      refine exists_congr fun m => ?_
      have a := a m
      have b := b m
      constructor
      · intro h
        rw [abs_lt] at h
        exact ⟨(cell_le hn _ _ _).2 (by linarith), (le_cell hn _ _ _).2 (by linarith)⟩
      · rintro ⟨c, d⟩
        rw [abs_lt]
        have c' : ¬ n * t + m * n ≤ st n σ R φ r := fun h => a (le_antisymm h c)
        have d' : ¬ en n σ R φ r ≤ n * t + m * n := fun h => b (le_antisymm d h)
        rw [st, le_cell hn, not_le] at c'
        rw [en, cell_le hn, not_le] at d'
        constructor <;> linarith
  · have h0 : hw σ R r = 0 := Real.arccos_eq_zero.2 hg.le
    have key : ∀ᵐ t : ℝ, ¬ arcInd n (st n σ R φ r) (en n σ R φ r) (n * t) = 1 := by
      filter_upwards [ae_ne hn (st n σ R φ r)] with t a
      rw [arcInd_eq_one]
      rintro ⟨m, c, d⟩
      refine a m (le_antisymm (d.trans_eq ?_) c)
      simp [st, en, h0]
    have hno : ∀ t, ¬ nsq (circ r (2 * Real.pi * t) - circ R φ) ≤ σ := fun t => no_arc hr hR hg _ _
    exact ⟨key.mono fun t ht => iff_of_false (hno t) ht, key.mono fun t ht => iff_of_false (fun h => hno t h.le) ht⟩

/-- distance of the center of the disk `a` from `0`, for `N` -/
def Rn (a : ℤ × ℤ) (y : PQ) : ℝ := √(nsq (y - latPt a.1 a.2))
/-- the same for `M` -/
def Rm (a : ℤ × ℤ) (y : PQ) : ℝ := √(nsq (dir y - latPt a.1 a.2))

/-- the start of a lens: of two arcs `[s, e]`, `[s', e']` -/
def lst (s s' : PQ → ℝ) (y : PQ) : ℝ := max (s y) (s' y)
/-- the end of a lens, not before its start -/
def len (s e s' e' : PQ → ℝ) (y : PQ) : ℝ := max (lst s s' y) (min (e y) (e' y))

/-- the ends of an arc lie in the allowed range -/
theorem ends_range {n M : ℕ} {σ R r φ : ℝ} (hr : 0 < r) (hR : 0 < R) (hσ : σ ≤ R ^ 2) (hφ : |φ| ≤ 2 * Real.pi * (M - 1) - Real.pi / 2) :
    st n σ R φ r ≤ en n σ R φ r ∧ en n σ R φ r ≤ st n σ R φ r + n ∧ |st n σ R φ r| + n ≤ M * n ∧ |en n σ R φ r| + n ≤ M * n := by
  have h1 := (hw_lt hr hR hσ).2
  have h0 : 0 ≤ hw σ R r := Real.arccos_nonneg _
  have hp := Real.pi_pos
  have h2 := Real.two_pi_pos
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [abs_le] at hφ
  have key : ∀ u : ℝ, |u| ≤ 2 * Real.pi * (M - 1) → |n * u / (2 * Real.pi)| + n ≤ M * n := by
    intro u hu
    have : |n * u / (2 * Real.pi)| ≤ (M - 1) * n := by
      rw [abs_div, abs_mul, abs_of_nonneg hn, abs_of_pos h2, div_le_iff₀ h2]
      nlinarith [mul_le_mul_of_nonneg_left hu hn]
    linarith
  refine ⟨?_, ?_, key _ (abs_le.2 ⟨by linarith, by linarith⟩), key _ (abs_le.2 ⟨by linarith, by linarith⟩)⟩
  · unfold st en
    gcongr
    linarith
  · unfold st en
    rw [div_add' _ _ _ h2.ne']
    gcongr
    nlinarith [mul_nonneg hn (show 0 ≤ 2 * Real.pi - 2 * hw σ R r by linarith)]

theorem measurable_st (n : ℕ) {σ R φ : PQ → ℝ} (r : ℝ) (hσ : Measurable σ) (hR : Measurable R) (hφ : Measurable φ) :
    Measurable (fun y => st n (σ y) (R y) (φ y) r) ∧ Measurable fun y => en n (σ y) (R y) (φ y) r := by
  have hw' : Measurable fun y => hw (σ y) (R y) r := by
    unfold hw gc
    exact Real.continuous_arccos.measurable.comp
      ((((hR.pow_const 2).const_add _).sub hσ).div (hR.const_mul _))
  exact ⟨((hφ.sub hw').const_mul _).div_const _, ((hφ.add hw').const_mul _).div_const _⟩

theorem measurable_Rn (a : ℤ × ℤ) : Measurable (Rn a) := (PartA2.measurable_nsq.comp (measurable_id.sub_const _)).sqrt
theorem measurable_dir : Measurable dir := by
  unfold dir
  exact PartA2.measurable_nsq.sqrt.inv.smul measurable_id
theorem measurable_Rm (a : ℤ × ℤ) : Measurable (Rm a) := (PartA2.measurable_nsq.comp (measurable_dir.sub_const _)).sqrt

theorem bm_good {f : PQ → PQ → ℝ} (hf : Good f) (r : ℝ) : BM fun t y => f (circ r (2 * Real.pi * t)) y :=
  ⟨hf.meas.comp (((PartA2.continuous_circ r).measurable.comp (measurable_fst.const_mul _)).prodMk measurable_snd), 1, fun _ _ => hf.bd _ _⟩

/-- **Digits of `M`**: `Φ a` is a polar angle of the center of the disk `a`. -/
theorem dig_fM {R : Set PQ} (hR : Region R) {n M : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) (F : Finset (ℤ × ℤ))
    (hF : ∀ y ∈ R, ∀ α, ∀ a, nsq (circ r α + latPt a.1 a.2 - dir y) < 1 → a ∈ F) (Φ : ℤ × ℤ → PQ → ℝ)
    (hΦm : ∀ a ∈ F, Measurable (Φ a)) (hΦ : ∀ a ∈ F, ∀ y ∈ R, dir y - latPt a.1 a.2 = circ (Rm a y) (Φ a y))
    (hΦM : ∀ a ∈ F, ∀ y ∈ R, |Φ a y| ≤ 2 * Real.pi * (M - 1) - Real.pi / 2) (i : ℤ) :
    dig (ProbabilityTheory.cond volume R) n (fun t y => fM (circ r (2 * Real.pi * t)) y) i =
      1 - ∑ a ∈ F, arcStr (ProbabilityTheory.cond volume R) n M (fun y => st n 1 (Rm a y) (Φ a y) r) (fun y => en n 1 (Rm a y) (Φ a y) r) i := by
  classical
  have := hR.isProbabilityMeasure
  have hmem : ∀ᵐ y ∂(ProbabilityTheory.cond volume R), y ∈ R := ProbabilityTheory.ae_cond_mem hR.meas
  have hpos : ∀ a, ∀ y ∈ R, 1 ≤ Rm a y := fun a y hy => Real.one_le_sqrt.2 (center_far_dir (hR.hex hy) (hR.lo y hy) a)
  have hms := fun a (ha : a ∈ F) => measurable_st n (σ := fun _ => 1) r measurable_const (measurable_Rm a) (hΦm a ha)
  have hb := fun a (ha : a ∈ F) => bm_arc n (hms a ha).1 (hms a ha).2
  have hrng := fun a (ha : a ∈ F) y (hy : y ∈ R) => ends_range (n := n) (σ := 1) hr (zero_lt_one.trans_le (hpos a y hy))
    (by nlinarith [hpos a y hy]) (hΦM a ha y hy)
  rw [dig_congr _ (bm_good good_fM r) ((bm_const 1).sub (BM.sum F hb)) hn, dig_sub _ (bm_const 1) (BM.sum F hb), dig_one, dig_sum _ F hb]
  · congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    exact dig_arc _ hn (hms a ha).1 (hms a ha).2 (hmem.mono fun y hy => (hrng a ha y hy).1) (hmem.mono fun y hy => (hrng a ha y hy).2.1)
      (hmem.mono fun y hy => (hrng a ha y hy).2.2.1) (hmem.mono fun y hy => (hrng a ha y hy).2.2.2) i
  · filter_upwards [hmem] with y hy
    have h0 : y ≠ 0 := by
      rintro rfl
      have := hR.lo _ hy
      norm_num [nsq] at this
    have h := (Finset.eventually_all F).2 fun a (_ : a ∈ F) =>
      (disk_arc hn (σ := 1) (φ := Φ a y) hr (zero_lt_one.trans_le (hpos a y hy)) (by nlinarith [hpos a y hy])).2
    filter_upwards [h] with t ht
    rw [fM_eq h0 F (hF y hy _)]
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    have e : circ r (2 * Real.pi * t) + latPt a.1 a.2 - dir y = circ r (2 * Real.pi * t) - circ (Rm a y) (Φ a y) := by
      rw [← hΦ a ha y hy]; abel
    rw [arcInd_eq, dM, e]
    simp only [ht a ha]

/-- a sum over ordered pairs of a symmetric function -/
theorem half_sum {ι : Type*} [DecidableEq ι] (F : Finset ι) (P : Finset (ι × ι)) (g : ι → ι → ℝ) (hg : ∀ a b, g a b = g b a)
    (hPF : ∀ q ∈ P, q.1 ∈ F ∧ q.2 ∈ F ∧ q.1 ≠ q.2 ∧ (q.2, q.1) ∉ P)
    (hP : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a, b) ∉ P → (b, a) ∉ P → g a b = 0) :
    (∑ a ∈ F, ∑ b ∈ F.erase a, g a b) / 2 = ∑ q ∈ P, g q.1 q.2 := by
  have h1 : ∑ q ∈ F.offDiag, g q.1 q.2 = ∑ a ∈ F, ∑ b ∈ F.erase a, g a b :=
    Finset.sum_finset_product' _ _ _ fun q => by
      simp only [Finset.mem_offDiag, Finset.mem_erase, ne_eq]
      tauto
  have h2 : ∑ q ∈ P ∪ P.image Prod.swap, g q.1 q.2 = ∑ q ∈ F.offDiag, g q.1 q.2 := by
    refine Finset.sum_subset ?_ ?_
    · intro q hq
      rw [Finset.mem_offDiag]
      rcases Finset.mem_union.1 hq with h | h
      · exact ⟨(hPF q h).1, (hPF q h).2.1, (hPF q h).2.2.1⟩
      · obtain ⟨q', h', rfl⟩ := Finset.mem_image.1 h
        exact ⟨(hPF q' h').2.1, (hPF q' h').1, (hPF q' h').2.2.1.symm⟩
    · intro q hq hq'
      rw [Finset.mem_offDiag] at hq
      rw [Finset.mem_union, not_or] at hq'
      exact hP _ hq.1 _ hq.2.1 hq.2.2 hq'.1 fun h => hq'.2 (Finset.mem_image.2 ⟨_, h, rfl⟩)
  have h3 : Disjoint P (P.image Prod.swap) := by
    rw [Finset.disjoint_left]
    intro q hq h
    obtain ⟨q', h', rfl⟩ := Finset.mem_image.1 h
    exact (hPF q' h').2.2.2 hq
  rw [← h1, ← h2, Finset.sum_union h3, Finset.sum_image Prod.swap_injective.injOn]
  have h4 : ∑ q ∈ P, g q.swap.1 q.swap.2 = ∑ q ∈ P, g q.1 q.2 := Finset.sum_congr rfl fun q _ => hg _ _
  rw [h4]; ring

/-- Two arcs meet in the lens, except for its end. -/
theorem lens_ae {n : ℕ} (hn : 0 < n) {σ R R' r φ φ' : ℝ} (hr : 0 < r) (hR : 0 < R) (hR' : 0 < R') (hσ : σ ≤ R ^ 2) (hσ' : σ ≤ R' ^ 2)
    (hφ : |φ - φ'| ≤ Real.pi) : ∀ᵐ t : ℝ, (arcInd n (st n σ R φ r) (en n σ R φ r) (n * t) = 1 ∧ arcInd n (st n σ R' φ' r) (en n σ R' φ' r) (n * t) = 1 ↔
      arcInd n (max (st n σ R φ r) (st n σ R' φ' r))
        (max (max (st n σ R φ r) (st n σ R' φ' r)) (min (en n σ R φ r) (en n σ R' φ' r))) (n * t) = 1) := by
  filter_upwards [ae_ne hn (max (st n σ R φ r) (st n σ R' φ' r))] with t ht
  have h1 : arcInd n (st n σ R φ r) (en n σ R φ r) (n * t) = 1 ↔ _ := arc_cell hn φ (hw σ R r) t
  have h2 : arcInd n (st n σ R' φ' r) (en n σ R' φ' r) (n * t) = 1 ↔ _ := arc_cell hn φ' (hw σ R' r) t
  rw [h1, h2, mem_lens_iff (hw_lt hr hR hσ).2 (hw_lt hr hR' hσ').2 hφ, arcInd_eq_one]
  refine exists_congr fun m => ?_
  have e1 : max (φ - hw σ R r) (φ' - hw σ R' r) ≤ 2 * Real.pi * t + m * (2 * Real.pi) ↔ max (st n σ R φ r) (st n σ R' φ' r) ≤ n * t + m * n := by
    rw [max_le_iff, max_le_iff, st, st, cell_le hn, cell_le hn]
  have e2 : 2 * Real.pi * t + m * (2 * Real.pi) ≤ min (φ + hw σ R r) (φ' + hw σ R' r) ↔ n * t + m * n ≤ min (en n σ R φ r) (en n σ R' φ' r) := by
    rw [le_min_iff, le_min_iff, en, en, le_cell hn, le_cell hn]
  rw [e1, e2]
  refine and_congr_right fun h => ⟨fun h' => le_max_of_le_right h', fun h' => ?_⟩
  exact (le_max_iff.1 h').resolve_left fun h'' => ht m (le_antisymm h'' h)

/-- **Digits of `N`**: disks and lenses. `P` lists the pairs of neighboring disks once; `Ψ q`, `Ψ' q` are polar angles of the two centers of the pair `q`
at most a half turn apart. -/
theorem dig_fN {R : Set PQ} (hR : Region R) {n M : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) (F : Finset (ℤ × ℤ))
    (hF : ∀ y ∈ R, ∀ α, ∀ a, nsq (circ r α + latPt a.1 a.2 - y) ≤ nsq y → a ∈ F) (Φ : ℤ × ℤ → PQ → ℝ)
    (hΦm : ∀ a ∈ F, Measurable (Φ a)) (hΦ : ∀ a ∈ F, ∀ y ∈ R, y - latPt a.1 a.2 = circ (Rn a y) (Φ a y))
    (hΦM : ∀ a ∈ F, ∀ y ∈ R, |Φ a y| ≤ 2 * Real.pi * (M - 1) - Real.pi / 2)
    (P : Finset ((ℤ × ℤ) × (ℤ × ℤ))) (hPF : ∀ q ∈ P, q.1 ∈ F ∧ q.2 ∈ F ∧ q.1 ≠ q.2 ∧ (q.2, q.1) ∉ P)
    (hP : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → nsq (latPt a.1 a.2 - latPt b.1 b.2) < 16 / 3 → (a, b) ∈ P ∨ (b, a) ∈ P)
    (Ψ Ψ' : (ℤ × ℤ) × (ℤ × ℤ) → PQ → ℝ) (hΨm : ∀ q ∈ P, Measurable (Ψ q) ∧ Measurable (Ψ' q))
    (hΨ : ∀ q ∈ P, ∀ y ∈ R, y - latPt q.1.1 q.1.2 = circ (Rn q.1 y) (Ψ q y) ∧ y - latPt q.2.1 q.2.2 = circ (Rn q.2 y) (Ψ' q y) ∧
      |Ψ q y - Ψ' q y| ≤ Real.pi ∧ |Ψ q y| ≤ 2 * Real.pi * (M - 1) - Real.pi / 2 ∧ |Ψ' q y| ≤ 2 * Real.pi * (M - 1) - Real.pi / 2) (i : ℤ) :
    dig (ProbabilityTheory.cond volume R) n (fun t y => fN (circ r (2 * Real.pi * t)) y) i =
      1 - ∑ a ∈ F, arcStr (ProbabilityTheory.cond volume R) n M (fun y => st n (nsq y) (Rn a y) (Φ a y) r) (fun y => en n (nsq y) (Rn a y) (Φ a y) r) i +
        ∑ q ∈ P, arcStr (ProbabilityTheory.cond volume R) n M
          (lst (fun y => st n (nsq y) (Rn q.1 y) (Ψ q y) r) (fun y => st n (nsq y) (Rn q.2 y) (Ψ' q y) r))
          (len (fun y => st n (nsq y) (Rn q.1 y) (Ψ q y) r) (fun y => en n (nsq y) (Rn q.1 y) (Ψ q y) r)
            (fun y => st n (nsq y) (Rn q.2 y) (Ψ' q y) r) (fun y => en n (nsq y) (Rn q.2 y) (Ψ' q y) r)) i := by
  classical
  have := hR.isProbabilityMeasure
  have hmem : ∀ᵐ y ∂(ProbabilityTheory.cond volume R), y ∈ R := ProbabilityTheory.ae_cond_mem hR.meas
  have hsq : ∀ a, ∀ y ∈ R, nsq y ≤ Rn a y ^ 2 := fun a y hy => by
    rw [Rn, Real.sq_sqrt (PartA1.nsq_nonneg _)]
    exact center_far (hR.hex hy) a
  have hpos : ∀ a, ∀ y ∈ R, 0 < Rn a y := fun a y hy =>
    Real.sqrt_pos.2 (zero_lt_one.trans_le ((hR.lo y hy).trans (center_far (hR.hex hy) a)))
  have hms := fun a (ha : a ∈ F) => measurable_st n r PartA2.measurable_nsq (measurable_Rn a) (hΦm a ha)
  have hb := fun a (ha : a ∈ F) => bm_arc n (hms a ha).1 (hms a ha).2
  have hrng := fun a (ha : a ∈ F) y (hy : y ∈ R) => ends_range (n := n) hr (hpos a y hy) (hsq a y hy) (hΦM a ha y hy)
  have hm1 := fun q (hq : q ∈ P) => measurable_st n r PartA2.measurable_nsq (measurable_Rn q.1) (hΨm q hq).1
  have hm2 := fun q (hq : q ∈ P) => measurable_st n r PartA2.measurable_nsq (measurable_Rn q.2) (hΨm q hq).2
  have hms' := fun q (hq : q ∈ P) => (hm1 q hq).1.max (hm2 q hq).1
  have hme' := fun q (hq : q ∈ P) => (hms' q hq).max ((hm1 q hq).2.min (hm2 q hq).2)
  have hb' := fun q (hq : q ∈ P) => bm_arc n (hms' q hq) (hme' q hq)
  have hr1 := fun q (hq : q ∈ P) y (hy : y ∈ R) => ends_range (n := n) hr (hpos q.1 y hy) (hsq q.1 y hy) (hΨ q hq y hy).2.2.2.1
  have hr2 := fun q (hq : q ∈ P) y (hy : y ∈ R) => ends_range (n := n) hr (hpos q.2 y hy) (hsq q.2 y hy) (hΨ q hq y hy).2.2.2.2
  rw [dig_congr _ (bm_good good_fN r) (((bm_const 1).sub (BM.sum F hb)).add (BM.sum P hb')) hn,
    dig_add _ ((bm_const 1).sub (BM.sum F hb)) (BM.sum P hb'), dig_sub _ (bm_const 1) (BM.sum F hb), dig_one, dig_sum _ F hb, dig_sum _ P hb']
  · congr 1
    · congr 1
      refine Finset.sum_congr rfl fun a ha => ?_
      exact dig_arc _ hn (hms a ha).1 (hms a ha).2 (hmem.mono fun y hy => (hrng a ha y hy).1) (hmem.mono fun y hy => (hrng a ha y hy).2.1)
        (hmem.mono fun y hy => (hrng a ha y hy).2.2.1) (hmem.mono fun y hy => (hrng a ha y hy).2.2.2) i
    · refine Finset.sum_congr rfl fun q hq => ?_
      have hs : ∀ y ∈ R, |max (st n (nsq y) (Rn q.1 y) (Ψ q y) r) (st n (nsq y) (Rn q.2 y) (Ψ' q y) r)| + n ≤ M * n := fun y hy => by
        rcases max_choice (st n (nsq y) (Rn q.1 y) (Ψ q y) r) (st n (nsq y) (Rn q.2 y) (Ψ' q y) r) with h | h <;> rw [h]
        · exact (hr1 q hq y hy).2.2.1
        · exact (hr2 q hq y hy).2.2.1
      refine dig_arc _ hn (hms' q hq) (hme' q hq) (Filter.Eventually.of_forall fun y => le_max_left _ _) (hmem.mono fun y hy => ?_)
        (hmem.mono hs) (hmem.mono fun y hy => ?_) i
      · refine max_le (le_add_of_nonneg_right (Nat.cast_nonneg n)) ((min_le_left _ _).trans ((hr1 q hq y hy).2.1.trans ?_))
        exact add_le_add_left (le_max_left _ _) _
      · rcases max_choice (max (st n (nsq y) (Rn q.1 y) (Ψ q y) r) (st n (nsq y) (Rn q.2 y) (Ψ' q y) r))
          (min (en n (nsq y) (Rn q.1 y) (Ψ q y) r) (en n (nsq y) (Rn q.2 y) (Ψ' q y) r)) with h | h <;> rw [h]
        · exact hs y hy
        · rcases min_choice (en n (nsq y) (Rn q.1 y) (Ψ q y) r) (en n (nsq y) (Rn q.2 y) (Ψ' q y) r) with h | h <;> rw [h]
          · exact (hr1 q hq y hy).2.2.2
          · exact (hr2 q hq y hy).2.2.2
  · filter_upwards [hmem] with y hy
    have h1 := (Finset.eventually_all F).2 fun a (_ : a ∈ F) => (disk_arc hn (φ := Φ a y) hr (hpos a y hy) (hsq a y hy)).1
    have h2 := (Finset.eventually_all P).2 fun q (_ : q ∈ P) => (disk_arc hn (φ := Ψ q y) hr (hpos q.1 y hy) (hsq q.1 y hy)).1
    have h3 := (Finset.eventually_all P).2 fun q (_ : q ∈ P) => (disk_arc hn (φ := Ψ' q y) hr (hpos q.2 y hy) (hsq q.2 y hy)).1
    have h4 := (Finset.eventually_all P).2 fun q (hq : q ∈ P) =>
      lens_ae hn hr (hpos q.1 y hy) (hpos q.2 y hy) (hsq q.1 y hy) (hsq q.2 y hy) (hΨ q hq y hy).2.2.1
    filter_upwards [h1, h2, h3, h4] with t h1 h2 h3 h4
    have e : ∀ (a : ℤ × ℤ) (c : PQ), y - latPt a.1 a.2 = c →
        circ r (2 * Real.pi * t) + latPt a.1 a.2 - y = circ r (2 * Real.pi * t) - c := fun a c h => by rw [← h]; abel
    rw [fN_eq (hR.hi y hy) F (hF y hy _), half_sum F P (fun a b => dN (circ r (2 * Real.pi * t)) y a * dN (circ r (2 * Real.pi * t)) y b)
      (fun a b => mul_comm _ _) hPF]
    · congr 1
      · congr 1
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [arcInd_eq, dN, e a _ (hΦ a ha y hy)]
        simp only [h1 a ha]
      · refine Finset.sum_congr rfl fun q hq => ?_
        rw [arcInd_eq, dN, dN, e _ _ (hΨ q hq y hy).1, e _ _ (hΨ q hq y hy).2.1]
        simp only [← h4 q hq, h2 q hq, h3 q hq, ite_and, ite_mul, one_mul, zero_mul]
    · intro a ha b hb hab h h'
      have h16 : 16 / 3 ≤ nsq (latPt a.1 a.2 - latPt b.1 b.2) := by
        by_contra hlt
        rcases hP a ha b hb hab (not_le.1 hlt) with h'' | h''
        · exact h h''
        · exact h' h''
      by_contra hne
      have ha1 : nsq (circ r (2 * Real.pi * t) + latPt a.1 a.2 - y) ≤ nsq y := by
        by_contra hh; exact hne (by simp [dN, hh])
      have hb1 : nsq (circ r (2 * Real.pi * t) + latPt b.1 b.2 - y) ≤ nsq y := by
        by_contra hh; exact hne (by simp [dN, hh])
      have hy43 := hR.hi y hy
      generalize nsq y = s at *
      generalize circ r (2 * Real.pi * t) = x at *
      generalize latPt a.1 a.2 = u at *
      generalize latPt b.1 b.2 = v at *
      simp only [nsq, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at *
      nlinarith [sq_nonneg ((x.1 + u.1 - y.1) + (x.1 + v.1 - y.1)), sq_nonneg ((x.2 + u.2 - y.2) + (x.2 + v.2 - y.2))]

end SigmaFifteen.Arcs
