import Solutions.Sigma15.Tile
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-!
# Part C: digits of arcs from their ends

All lengths in units of a cell of the rotation. An end at `z` contributes `H (z - i)` to the digit `i`.
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Ends
open MeasureTheory Finset

/-- positive part -/
def pp (u : ℝ) : ℝ := max u 0
/-- the part of `[0, 1]` below `u` -/
def H (u : ℝ) : ℝ := max 0 (min 1 u)

theorem H_eq (u : ℝ) : H u = pp u - pp (u - 1) := by
  unfold H pp
  rcases max_cases u 0 with h | h <;> rcases max_cases (u - 1) 0 with h' | h' <;>
    rcases min_cases 1 u with h2 | h2 <;> rcases max_cases 0 (min 1 u) with h3 | h3 <;> linarith

/-- The error of the chord of the positive part between `a` and `b`. -/
def chord (a b p : ℝ) : ℝ := (1 - p) * pp a + p * pp b - pp ((1 - p) * a + p * b)

theorem pp_nonneg (u : ℝ) : 0 ≤ pp u := le_max_right _ _
theorem le_pp (u : ℝ) : u ≤ pp u := le_max_left _ _
theorem pp_of_nonneg {u : ℝ} (h : 0 ≤ u) : pp u = u := max_eq_left h
theorem pp_of_nonpos {u : ℝ} (h : u ≤ 0) : pp u = 0 := max_eq_right h
theorem pp_mono {u v : ℝ} (h : u ≤ v) : pp u ≤ pp v := max_le_max_right 0 h
theorem continuous_pp : Continuous pp := continuous_id.max continuous_const

theorem chord_symm (a b p : ℝ) : chord b a (1 - p) = chord a b p := by
  unfold chord
  rw [show (1 - (1 - p)) * b + (1 - p) * a = (1 - p) * a + p * b by ring]
  ring

/-- the chord error for a nonnegative interpolated value -/
theorem chord_pos {a b p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hab : a ≤ b) (hm : 0 ≤ (1 - p) * a + p * b) :
    chord a b p = (1 - p) * pp (-a) := by
  obtain ⟨h0, h1⟩ := hp
  have hb : 0 ≤ b := by nlinarith
  unfold chord
  rw [pp_of_nonneg hm, pp_of_nonneg hb]
  rcases le_total 0 a with h | h
  · rw [pp_of_nonneg h, pp_of_nonpos (by linarith : -a ≤ 0)]; ring
  · rw [pp_of_nonpos h, pp_of_nonneg (by linarith : 0 ≤ -a)]; ring

theorem chord_neg {a b p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hab : a ≤ b) (hm : (1 - p) * a + p * b ≤ 0) :
    chord a b p = p * pp b := by
  obtain ⟨h0, h1⟩ := hp
  have ha : a ≤ 0 := by nlinarith
  unfold chord
  rw [pp_of_nonpos hm, pp_of_nonpos ha]; ring

theorem chord_nonneg {a b p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ chord a b p := by
  wlog hab : a ≤ b generalizing a b p
  · rw [← chord_symm]
    exact this ⟨by linarith [hp.2], by linarith [hp.1]⟩ (le_of_not_ge hab)
  rcases le_total 0 ((1 - p) * a + p * b) with h | h
  · rw [chord_pos hp hab h]; exact mul_nonneg (by linarith [hp.2]) (pp_nonneg _)
  · rw [chord_neg hp hab h]; exact mul_nonneg hp.1 (pp_nonneg _)
theorem chord_le {a b p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) : chord a b p ≤ p * (1 - p) * |b - a| := by
  wlog hab : a ≤ b generalizing a b p
  · rw [← chord_symm, abs_sub_comm]
    have := this (a := b) (b := a) (p := 1 - p) ⟨by linarith [hp.2], by linarith [hp.1]⟩ (le_of_not_ge hab)
    linarith
  rw [abs_of_nonneg (by linarith)]
  obtain ⟨h0, h1⟩ := hp
  have h2 : 0 ≤ p * (1 - p) * (b - a) := mul_nonneg (mul_nonneg h0 (by linarith)) (by linarith)
  rcases le_total 0 ((1 - p) * a + p * b) with h | h
  · rw [chord_pos ⟨h0, h1⟩ hab h]
    rcases le_total 0 (-a) with h' | h'
    · rw [pp_of_nonneg h']; nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - p) h]
    · rw [pp_of_nonpos h']; linarith
  · rw [chord_neg ⟨h0, h1⟩ hab h]
    rcases le_total 0 b with h' | h'
    · rw [pp_of_nonneg h']; nlinarith [mul_nonneg h0 (by linarith : 0 ≤ -((1 - p) * a + p * b))]
    · rw [pp_of_nonpos h']; linarith
theorem chord_eq_zero {a b p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (h : (0 ≤ a ∧ 0 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0)) : chord a b p = 0 := by
  obtain ⟨h0, h1⟩ := hp
  have h1' : 0 ≤ 1 - p := by linarith
  unfold chord
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [pp_of_nonneg ha, pp_of_nonneg hb, pp_of_nonneg (by positivity)]; ring
  · rw [pp_of_nonpos ha, pp_of_nonpos hb, pp_of_nonpos (by nlinarith)]; ring
theorem chord_le_kink_aux {a b p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (ha : a < 0) (hb : 0 < b) :
    chord a b p ≤ -(a * b) / (b - a) := by
  rw [le_div_iff₀ (by linarith)]
  rcases le_total 0 ((1 - p) * a + p * b) with h | h
  · rw [chord_pos hp (by linarith) h, pp_of_nonneg (by linarith)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ -a) h]
  · rw [chord_neg hp (by linarith) h, pp_of_nonneg hb.le]
    nlinarith [mul_nonneg hb.le (by linarith : 0 ≤ -((1 - p) * a + p * b))]

/-- With `a = m - S`, `b = m + S` this is `(S² - m²) / (2 S)`. -/
theorem chord_le_kink {a b p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (ha : a < 0) (hb : 0 < b) :
    chord a b p ≤ -(a * b) / (b - a) ∧ chord b a p ≤ -(a * b) / (b - a) := by
  refine ⟨chord_le_kink_aux hp ha hb, ?_⟩
  rw [← chord_symm]
  exact chord_le_kink_aux ⟨by linarith [hp.2], by linarith [hp.1]⟩ ha hb
theorem hasDerivAt_pp_pow (k : ℕ) (u : ℝ) : HasDerivAt (fun u => pp u ^ (k + 2)) ((k + 2 : ℕ) * pp u ^ (k + 1)) u := by
  rcases lt_trichotomy u 0 with h | h | h
  · rw [pp_of_nonpos h.le, zero_pow (by omega), mul_zero]
    refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with x hx
    rw [pp_of_nonpos (le_of_lt hx), zero_pow (by omega)]
  · subst h
    rw [← hasDerivWithinAt_univ, ← Set.Ici_union_Iic (a := (0 : ℝ))]
    refine HasDerivWithinAt.union ?_ ?_
    · have h := (hasDerivAt_pow (k + 2) (0 : ℝ)).hasDerivWithinAt (s := Set.Ici 0)
      rw [pp_of_nonneg le_rfl]
      exact h.congr (fun x hx => by rw [pp_of_nonneg hx]) (by rw [pp_of_nonneg le_rfl])
    · rw [pp_of_nonpos le_rfl, zero_pow (by omega), mul_zero]
      exact (hasDerivWithinAt_const (0 : ℝ) (Set.Iic 0) (0 : ℝ)).congr
        (fun x hx => by rw [pp_of_nonpos hx, zero_pow (by omega)]) (by rw [pp_of_nonpos le_rfl, zero_pow (by omega)])
  · rw [pp_of_nonneg h.le]
    refine (hasDerivAt_pow (k + 2) u).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with x hx
    rw [pp_of_nonneg (le_of_lt hx)]

/-- the antiderivative of a power of the positive part of a linear function -/
theorem integral_pp_pow (k : ℕ) {l : ℝ} (hl : l ≠ 0) (c x y : ℝ) :
    ∫ v in x..y, pp (c + l * v) ^ (k + 1) = (pp (c + l * y) ^ (k + 2) - pp (c + l * x) ^ (k + 2)) / ((k + 2 : ℕ) * l) := by
  have hk : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have h : ∀ v ∈ Set.uIcc x y, HasDerivAt (fun v => pp (c + l * v) ^ (k + 2) / ((k + 2 : ℕ) * l)) (pp (c + l * v) ^ (k + 1)) v := by
    intro v _
    have h1 : HasDerivAt (fun v => c + l * v) l v := by
      simpa using ((hasDerivAt_id v).const_mul l).const_add c
    have h2 := ((hasDerivAt_pp_pow k (c + l * v)).comp v h1).div_const ((k + 2 : ℕ) * l)
    exact h2.congr_deriv (by field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h]
  · ring
  · exact (((continuous_pp.comp (by fun_prop : Continuous fun v => c + l * v)).pow _)).intervalIntegrable _ _

theorem integral_pp {l : ℝ} (hl : l ≠ 0) (c x y : ℝ) :
    ∫ v in x..y, pp (c + l * v) = (pp (c + l * y) ^ 2 - pp (c + l * x) ^ 2) / (2 * l) := by
  simpa using integral_pp_pow 0 hl c x y

/-- a function that grows at a rate of at least `s` has a zero, or an end of the interval in its place -/
theorem exists_zero {m : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (hm : ∀ v ∈ Set.Icc (-1 : ℝ) 1, ∀ v' ∈ Set.Icc (-1 : ℝ) 1, v ≤ v' → s * (v' - v) ≤ m v' - m v) :
    ∃ v₀ ∈ Set.Icc (-1 : ℝ) 1, (∀ v ∈ Set.Ioo v₀ 1, s * (v - v₀) ≤ m v) ∧ ∀ v ∈ Set.Ioo (-1) v₀, m v ≤ s * (v - v₀) := by
  set S : Set ℝ := {v | v ∈ Set.Icc (-1 : ℝ) 1 ∧ (v = -1 ∨ m v ≤ 0)} with hS
  have hne : (-1 : ℝ) ∈ S := ⟨⟨le_rfl, by norm_num⟩, Or.inl rfl⟩
  have hbd : BddAbove S := ⟨1, fun v hv => hv.1.2⟩
  have hl : -1 ≤ sSup S := le_csSup hbd hne
  have hu : sSup S ≤ 1 := csSup_le ⟨_, hne⟩ fun v hv => hv.1.2
  refine ⟨sSup S, ⟨hl, hu⟩, ?_, ?_⟩
  · intro v hv
    have key : ∀ w ∈ Set.Ioc (sSup S) v, 0 < m w := by
      intro w hw
      by_contra hc
      have : w ≤ sSup S := le_csSup hbd ⟨⟨by linarith [hw.1], by linarith [hw.2, hv.2]⟩, Or.inr (not_lt.mp hc)⟩
      linarith [hw.1]
    by_contra hc
    rw [not_le] at hc
    have h1 := key v ⟨hv.1, le_rfl⟩
    have h2 : 0 < m v / s := div_pos h1 hs
    have h3 : m v / s < v - sSup S := by rw [div_lt_iff₀ hs]; linarith
    have h4 := key (v - m v / s) ⟨by linarith, by linarith⟩
    have h5 := hm (v - m v / s) ⟨by linarith, by linarith [hv.2]⟩ v ⟨by linarith [hv.1], hv.2.le⟩ (by linarith)
    have h6 : s * (v - (v - m v / s)) = m v := by field_simp; ring
    linarith
  · intro v hv
    have key : ∀ u, v ≤ u → u < sSup S → m v < s * (v - u) := by
      intro u hu1 hu2
      obtain ⟨w, hw, hw'⟩ := exists_lt_of_lt_csSup ⟨_, hne⟩ hu2
      have h1 := hm v ⟨hv.1.le, by linarith [hv.2]⟩ w hw.1 (by linarith)
      have h2 : m w ≤ 0 := hw.2.resolve_left (by linarith [hv.1])
      nlinarith
    by_contra hc
    rw [not_le] at hc
    have h1 := key v le_rfl hv.2
    have h2 : m v / s < 0 := div_neg_of_neg_of_pos (by linarith) hs
    have h3 : v - sSup S < m v / s := by rw [lt_div_iff₀ hs]; linarith
    have h4 := key (v - m v / s) (by linarith) (by linarith)
    have h6 : s * (v - (v - m v / s)) = m v := by field_simp; ring
    linarith

theorem chord_mean_aux {a b : ℝ → ℝ} {p d s : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hs : 0 < s) (ha : Measurable a) (hb : Measurable b)
    (hd : ∀ v ∈ Set.Icc (-1 : ℝ) 1, b v - a v ≤ d)
    (hsign : ∀ v ∈ Set.Icc (-1 : ℝ) 1, a v ≤ b v)
    (hm : ∀ v ∈ Set.Icc (-1 : ℝ) 1, ∀ v' ∈ Set.Icc (-1 : ℝ) 1, v ≤ v' →
      s * (v' - v) ≤ ((1 - p) * a v' + p * b v') - ((1 - p) * a v + p * b v)) :
    (∫ v in (-1 : ℝ)..1, chord (a v) (b v) p) / 2 ≤ d ^ 2 / (16 * s) := by
  obtain ⟨v₀, hv₀, h1, h2⟩ := exists_zero (m := fun v => (1 - p) * a v + p * b v) hs hm
  have hp0 := hp.1
  have hp1 : 0 ≤ 1 - p := by linarith [hp.2]
  have hd0 : 0 ≤ d := by linarith [hd v₀ hv₀, hsign v₀ hv₀]
  have hmeas : Measurable fun v => chord (a v) (b v) p := by
    unfold chord
    have := continuous_pp.measurable
    fun_prop
  have hint : ∀ x y : ℝ, x ∈ Set.Icc (-1 : ℝ) 1 → y ∈ Set.Icc (-1 : ℝ) 1 → x ≤ y →
      IntervalIntegrable (fun v => chord (a v) (b v) p) volume x y := by
    intro x y hx hy hxy
    refine (intervalIntegrable_const (c := p * (1 - p) * d)).mono_fun' hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_uIoc).mpr (Filter.Eventually.of_forall fun v hv => ?_)
    rw [Set.uIoc_of_le hxy] at hv
    have hv' : v ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1, hv.1], by linarith [hy.2, hv.2]⟩
    simp only
    rw [Real.norm_of_nonneg (chord_nonneg hp)]
    refine (chord_le hp).trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hp0 hp1))
    rw [abs_of_nonneg (by linarith [hsign v hv'])]
    exact hd v hv'
  have hc : ∀ c l : ℝ, Continuous fun v => pp (c + l * v) := fun c l => continuous_pp.comp (by fun_prop)
  have i1 : ∫ v in (-1 : ℝ)..v₀, chord (a v) (b v) p ≤ ∫ v in (-1 : ℝ)..v₀, p * pp (((1 - p) * d - s * v₀) + s * v) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hv₀.1 (hint _ _ (by norm_num) hv₀ hv₀.1)
      (((hc _ _).const_mul p).intervalIntegrable _ _) ?_
    intro v hv
    have hv' : v ∈ Set.Icc (-1 : ℝ) 1 := ⟨hv.1.le, by linarith [hv.2, hv₀.2]⟩
    have h3 := h2 v hv
    have h4 : s * (v - v₀) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs.le (by linarith [hv.2])
    rw [chord_neg hp (hsign v hv') (by linarith)]
    refine mul_le_mul_of_nonneg_left (pp_mono ?_) hp0
    nlinarith [mul_le_mul_of_nonneg_left (hd v hv') hp1]
  have i2 : ∫ v in v₀..1, chord (a v) (b v) p ≤ ∫ v in v₀..1, (1 - p) * pp ((p * d + s * v₀) + (-s) * v) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hv₀.2 (hint _ _ hv₀ (by norm_num) hv₀.2)
      (((hc _ _).const_mul _).intervalIntegrable _ _) ?_
    intro v hv
    have hv' : v ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hv.1, hv₀.1], hv.2.le⟩
    have h3 := h1 v hv
    have h4 : 0 ≤ s * (v - v₀) := mul_nonneg hs.le (by linarith [hv.1])
    rw [chord_pos hp (hsign v hv') (by linarith)]
    refine mul_le_mul_of_nonneg_left (pp_mono ?_) hp1
    nlinarith [mul_le_mul_of_nonneg_left (hd v hv') hp0]
  rw [intervalIntegral.integral_const_mul, integral_pp hs.ne'] at i1
  rw [intervalIntegral.integral_const_mul, integral_pp (neg_ne_zero.mpr hs.ne')] at i2
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint _ v₀ (by norm_num) hv₀ hv₀.1) (hint v₀ _ hv₀ (by norm_num) hv₀.2)]
  rw [show (1 - p) * d - s * v₀ + s * v₀ = (1 - p) * d by ring, pp_of_nonneg (mul_nonneg hp1 hd0)] at i1
  rw [show p * d + s * v₀ + -s * v₀ = p * d by ring, pp_of_nonneg (mul_nonneg hp0 hd0)] at i2
  set q1 := pp ((1 - p) * d - s * v₀ + s * -1)
  set q2 := pp (p * d + s * v₀ + -s * 1)
  have j1 : p * ((((1 - p) * d) ^ 2 - q1 ^ 2) / (2 * s)) ≤ p * (((1 - p) * d) ^ 2 / (2 * s)) := by
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by linarith)) hp0
    linarith [sq_nonneg q1]
  have j2 : (1 - p) * ((q2 ^ 2 - (p * d) ^ 2) / (2 * -s)) ≤ (1 - p) * ((p * d) ^ 2 / (2 * s)) := by
    refine mul_le_mul_of_nonneg_left ?_ hp1
    rw [show (q2 ^ 2 - (p * d) ^ 2) / (2 * -s) = ((p * d) ^ 2 - q2 ^ 2) / (2 * s) by field_simp; ring]
    exact div_le_div_of_nonneg_right (by linarith [sq_nonneg q2]) (by linarith)
  have j3 : p * (((1 - p) * d) ^ 2 / (2 * s)) + (1 - p) * ((p * d) ^ 2 / (2 * s)) = (4 * (p * (1 - p))) * (d ^ 2 / (8 * s)) := by
    field_simp; ring
  have j4 : (4 * (p * (1 - p))) * (d ^ 2 / (8 * s)) ≤ 1 * (d ^ 2 / (8 * s)) :=
    mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (2 * p - 1)]) (by positivity)
  have j5 : d ^ 2 / (16 * s) = d ^ 2 / (8 * s) / 2 := by field_simp; ring
  linarith

/-- If the end also moves with a parameter `v`, at a rate of at least `s`, the mean of the chord error is at most `d² / (16 s)`. -/
theorem chord_mean {a b : ℝ → ℝ} {p d s : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hs : 0 < s) (ha : Measurable a) (hb : Measurable b)
    (hd : ∀ v ∈ Set.Icc (-1 : ℝ) 1, |b v - a v| ≤ d)
    (hsign : (∀ v ∈ Set.Icc (-1 : ℝ) 1, a v ≤ b v) ∨ ∀ v ∈ Set.Icc (-1 : ℝ) 1, b v ≤ a v)
    (hm : ∀ v ∈ Set.Icc (-1 : ℝ) 1, ∀ v' ∈ Set.Icc (-1 : ℝ) 1, v ≤ v' →
      s * (v' - v) ≤ ((1 - p) * a v' + p * b v') - ((1 - p) * a v + p * b v)) :
    (∫ v in (-1 : ℝ)..1, chord (a v) (b v) p) / 2 ≤ d ^ 2 / (16 * s) := by
  rcases hsign with h | h
  · exact chord_mean_aux hp hs ha hb (fun v hv => (le_abs_self _).trans (hd v hv)) h hm
  · simp_rw [← chord_symm (a _) (b _) p]
    refine chord_mean_aux ⟨by linarith [hp.2], by linarith [hp.1]⟩ hs hb ha
      (fun v hv => (by linarith [neg_abs_le (b v - a v)] : a v - b v ≤ |b v - a v|).trans (hd v hv)) h ?_
    intro v hv v' hv' hvv
    linarith [hm v hv v' hv' hvv]

section
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem integrable_pp [IsFiniteMeasure μ] {z : Ω → ℝ} (hz : Integrable z μ) (x : ℝ) : Integrable (fun ω => pp (z ω - x)) μ :=
  (hz.sub (integrable_const x)).pos_part

omit [IsProbabilityMeasure μ] in
theorem integral_H [IsFiniteMeasure μ] {z : Ω → ℝ} (hz : Integrable z μ) (x : ℝ) :
    ∫ ω, H (z ω - x) ∂μ = ∫ ω, pp (z ω - x) ∂μ - ∫ ω, pp (z ω - (x + 1)) ∂μ := by
  rw [← integral_sub (integrable_pp μ hz _) (integrable_pp μ hz _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [H_eq, sub_sub]

/-- **Two ends that differ little** (quadrature, curvature): the partial sums differ by at most `κ`, only near the end, and the mean of the difference is
released in one digit `j`. -/
theorem perturb {z z' : Ω → ℝ} (hz : Measurable z) (hz' : Measurable z') {κ κ₁ lo hi : ℝ}
    (hd : ∀ ω, |z ω - z' ω| ≤ κ) (hm : |∫ ω, (z ω - z' ω) ∂μ| ≤ κ₁)
    (hr : ∀ ω, z ω ∈ Set.Icc lo hi) (hr' : ∀ ω, z' ω ∈ Set.Icc lo hi) {j : ℤ} (hj : lo < j + 1) (hj' : (j : ℝ) < hi) :
    ∃ E ρ : ℤ → ℝ, ∀ i : ℤ, ∫ ω, H (z ω - i) ∂μ = ∫ ω, H (z' ω - i) ∂μ + (E i - E (i - 1)) + ρ i ∧
      |E i| ≤ κ ∧ (¬ (lo < i + 1 ∧ (i : ℝ) + 1 < hi) → E i = 0) ∧ |ρ i| ≤ κ₁ ∧ (i ≠ j → ρ i = 0) := by
  have iz : Integrable z μ := Integrable.of_mem_Icc lo hi hz.aemeasurable (Filter.Eventually.of_forall hr)
  have iz' : Integrable z' μ := Integrable.of_mem_Icc lo hi hz'.aemeasurable (Filter.Eventually.of_forall hr')
  set δ := ∫ ω, (z ω - z' ω) ∂μ with hδ
  set D : ℝ → ℝ := fun x => ∫ ω, pp (z ω - x) ∂μ - ∫ ω, pp (z' ω - x) ∂μ with hD
  have D_eq : ∀ x, D x = ∫ ω, (pp (z ω - x) - pp (z' ω - x)) ∂μ := fun x =>
    (integral_sub (integrable_pp μ iz x) (integrable_pp μ iz' x)).symm
  have bd : ∀ g : Ω → ℝ, (∀ ω, |g ω| ≤ κ) → |∫ ω, g ω ∂μ| ≤ κ := by
    intro g hg
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := g) (C := κ) (Filter.Eventually.of_forall hg)
    simpa using this
  have D1 : ∀ x, |-D x| ≤ κ := by
    intro x
    rw [abs_neg, D_eq]
    refine bd _ fun ω => le_trans ?_ (hd ω)
    have := abs_max_sub_max_le_abs (z ω - x) (z' ω - x) 0
    simpa [pp] using this
  have D2 : ∀ x, |δ - D x| ≤ κ := by
    intro x
    rw [D_eq, hδ, ← integral_sub (f := fun ω => z ω - z' ω) (g := fun ω => pp (z ω - x) - pp (z' ω - x)) (iz.sub iz')
      ((integrable_pp μ iz x).sub (integrable_pp μ iz' x))]
    refine bd _ fun ω => le_trans ?_ (hd ω)
    have := abs_min_sub_min_le_max (z ω - x) 0 (z' ω - x) 0
    have e : ∀ u : ℝ, min u 0 = u - pp u := fun u => by
      unfold pp; linarith [min_add_max u 0]
    rw [e, e] at this
    simp only [sub_self, abs_zero] at this
    rw [max_eq_left (abs_nonneg _)] at this
    refine (le_of_eq ?_).trans (this.trans (le_of_eq ?_)) <;> congr 1 <;> ring
  have D3 : ∀ x, x ≤ lo → D x = δ := by
    intro x hx
    rw [D_eq, hδ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    beta_reduce
    rw [pp_of_nonneg (by linarith [(hr ω).1]), pp_of_nonneg (by linarith [(hr' ω).1])]; ring
  have D4 : ∀ x, hi ≤ x → D x = 0 := by
    intro x hx
    rw [D_eq]
    refine (integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)).trans (integral_zero Ω ℝ)
    beta_reduce
    rw [pp_of_nonpos (by linarith [(hr ω).2]), pp_of_nonpos (by linarith [(hr' ω).2])]; ring
  refine ⟨fun i => if i + 1 ≤ j then δ - D (i + 1) else -D (i + 1), fun i => if i = j then δ else 0, fun i => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [integral_H μ iz, integral_H μ iz']
    have e : ((i - 1 : ℤ) : ℝ) + 1 = i := by push_cast; ring
    simp only [e, hD]
    rcases lt_trichotomy i j with h | h | h
    · rw [if_pos (by omega), if_pos (by omega), if_neg (by omega)]; ring
    · rw [if_neg (by omega), if_pos (by omega), if_pos h]; ring
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
  · dsimp only
    split_ifs
    · exact D2 _
    · exact D1 _
  · intro h
    dsimp only
    by_cases hlo : lo < (i : ℝ) + 1
    · have h' : hi ≤ (i : ℝ) + 1 := by
        by_contra hc
        exact h ⟨hlo, not_le.mp hc⟩
      have : ¬ (i + 1 ≤ j) := by
        intro hc
        have : ((i + 1 : ℤ) : ℝ) ≤ j := by exact_mod_cast hc
        push_cast at this
        linarith
      rw [if_neg this, D4 _ h', neg_zero]
    · rw [not_lt] at hlo
      have : i + 1 ≤ j := by
        have : ((i + 1 : ℤ) : ℝ) < ((j + 1 : ℤ) : ℝ) := by push_cast; linarith
        have := Int.cast_lt.mp this
        omega
      rw [if_pos this, D3 _ hlo, sub_self]
  · dsimp only
    split_ifs
    · exact hm
    · rw [abs_zero]; exact (abs_nonneg _).trans hm
  · intro h
    dsimp only
    rw [if_neg h]

/-- **An end that moves linearly** with the distance: only chord errors at the grid angles that it passes, no rest. -/
theorem chord_dec {z₀ z₁ : Ω → ℝ} (h₀ : Measurable z₀) (h₁ : Measurable z₁) {lo hi p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hr₀ : ∀ ω, z₀ ω ∈ Set.Icc lo hi) (hr₁ : ∀ ω, z₁ ω ∈ Set.Icc lo hi) {χ : ℤ → ℝ}
    (hχ : ∀ x : ℤ, ∫ ω, chord (z₀ ω - x) (z₁ ω - x) p ∂μ ≤ χ x) :
    ∃ E : ℤ → ℝ, ∀ i : ℤ, ∫ ω, H ((1 - p) * z₀ ω + p * z₁ ω - i) ∂μ =
        ((1 - p) * ∫ ω, H (z₀ ω - i) ∂μ + p * ∫ ω, H (z₁ ω - i) ∂μ) + (E i - E (i - 1)) ∧
      |E i| ≤ χ (i + 1) ∧ (¬ (lo < i + 1 ∧ (i : ℝ) + 1 < hi) → E i = 0) := by
  have i₀ : Integrable z₀ μ := Integrable.of_mem_Icc lo hi h₀.aemeasurable (Filter.Eventually.of_forall hr₀)
  have i₁ : Integrable z₁ μ := Integrable.of_mem_Icc lo hi h₁.aemeasurable (Filter.Eventually.of_forall hr₁)
  have iz : Integrable (fun ω => (1 - p) * z₀ ω + p * z₁ ω) μ := (i₀.const_mul _).add (i₁.const_mul _)
  have C : ∀ x : ℝ, ∫ ω, chord (z₀ ω - x) (z₁ ω - x) p ∂μ =
      ((1 - p) * ∫ ω, pp (z₀ ω - x) ∂μ + p * ∫ ω, pp (z₁ ω - x) ∂μ) - ∫ ω, pp ((1 - p) * z₀ ω + p * z₁ ω - x) ∂μ := by
    intro x
    have j₀ := (integrable_pp μ i₀ x).const_mul (1 - p)
    have j₁ := (integrable_pp μ i₁ x).const_mul p
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add j₀ j₁,
      ← integral_sub (f := fun ω => (1 - p) * pp (z₀ ω - x) + p * pp (z₁ ω - x)) (j₀.add j₁) (integrable_pp μ iz x)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [chord]
    rw [show (1 - p) * (z₀ ω - x) + p * (z₁ ω - x) = (1 - p) * z₀ ω + p * z₁ ω - x by ring]
  refine ⟨fun i => ∫ ω, chord (z₀ ω - ((i : ℝ) + 1)) (z₁ ω - ((i : ℝ) + 1)) p ∂μ, fun i => ⟨?_, ?_, ?_⟩⟩
  · have e : ((i - 1 : ℤ) : ℝ) + 1 = i := by push_cast; ring
    simp only [e, C]
    rw [integral_H μ iz, integral_H μ i₀, integral_H μ i₁]
    ring
  · dsimp only
    rw [abs_of_nonneg (integral_nonneg fun ω => chord_nonneg hp)]
    simpa using hχ (i + 1)
  · intro h
    refine (integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)).trans (integral_zero Ω ℝ)
    refine chord_eq_zero hp ?_
    by_cases hlo : lo < (i : ℝ) + 1
    · have h' : hi ≤ (i : ℝ) + 1 := by
        by_contra hc
        exact h ⟨hlo, not_le.mp hc⟩
      exact Or.inr ⟨by linarith [(hr₀ ω).2], by linarith [(hr₁ ω).2]⟩
    · rw [not_lt] at hlo
      exact Or.inl ⟨by linarith [(hr₀ ω).1], by linarith [(hr₁ ω).1]⟩
end

/-! ### Means over a box: closed form -/

/-- the cube of the positive part -/
def c3 (u : ℝ) : ℝ := pp u ^ 3

/-- `tri` of `ends.cpp`: the mean of `(m + x + y)₊` over `|x| ≤ a`, `|y| ≤ b`. -/
theorem box_mean {m a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ x in (-a)..a, ∫ y in (-b)..b, pp (m + x + y)) / (4 * a * b) =
      (c3 (m + a + b) - c3 (m + a - b) - c3 (m - a + b) + c3 (m - a - b)) / (24 * a * b) := by
  have h1 : ∀ x : ℝ, ∫ y in (-b)..b, pp (m + x + y) = (pp ((m + b) + 1 * x) ^ (1 + 1) - pp ((m - b) + 1 * x) ^ (1 + 1)) / 2 := by
    intro x
    have := integral_pp one_ne_zero (m + x) (-b) b
    simp only [one_mul, mul_one] at this
    rw [this]
    ring_nf
  have hc : ∀ c : ℝ, IntervalIntegrable (fun x => pp (c + 1 * x) ^ (1 + 1)) volume (-a) a := fun c =>
    ((continuous_pp.comp (by fun_prop : Continuous fun x => c + 1 * x)).pow _).intervalIntegrable _ _
  simp_rw [h1]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (hc _) (hc _), integral_pp_pow 1 one_ne_zero,
    integral_pp_pow 1 one_ne_zero]
  unfold c3
  rw [show m + b + 1 * a = m + a + b by ring, show m + b + 1 * -a = m - a + b by ring, show m - b + 1 * a = m + a - b by ring,
    show m - b + 1 * -a = m - a - b by ring]
  push_cast
  field_simp
  ring

theorem box_mean_one {m a : ℝ} (ha : 0 < a) :
    (∫ x in (-a)..a, pp (m + x)) / (2 * a) = (pp (m + a) ^ 2 - pp (m - a) ^ 2) / (4 * a) := by
  have := integral_pp one_ne_zero m (-a) a
  simp only [one_mul, mul_one] at this
  rw [this, ← sub_eq_add_neg]
  field_simp
  ring

/-! ### Curvature -/

theorem interp_upper {F F' F'' : ℝ → ℝ} {r₀ r₁ K : ℝ} (h01 : r₀ ≤ r₁) (h1 : ∀ r ∈ Set.Icc r₀ r₁, HasDerivAt F (F' r) r)
    (h2 : ∀ r ∈ Set.Icc r₀ r₁, HasDerivAt F' (F'' r) r) (hK : ∀ r ∈ Set.Icc r₀ r₁, |F'' r| ≤ K) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) : F ((1 - p) * r₀ + p * r₁) - ((1 - p) * F r₀ + p * F r₁) ≤ K * (r₁ - r₀) ^ 2 / 8 := by
  have sub : interior (Set.Icc r₀ r₁) ⊆ Set.Icc r₀ r₁ := interior_subset
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK r₀ ⟨le_rfl, h01⟩)
  have d1 : ∀ r ∈ Set.Icc r₀ r₁, HasDerivAt (fun r => K / 2 * r ^ 2 + F r) (K * r + F' r) r := by
    intro r hr
    have := ((hasDerivAt_pow 2 r).const_mul (K / 2)).add (h1 r hr)
    exact this.congr_deriv (by push_cast; ring)
  have d2 : ∀ r ∈ Set.Icc r₀ r₁, HasDerivAt (fun r => K * r + F' r) (K + F'' r) r := by
    intro r hr
    have := ((hasDerivAt_id r).const_mul K).add (h2 r hr)
    exact this.congr_deriv (by ring)
  have cv : ConvexOn ℝ (Set.Icc r₀ r₁) (fun r => K / 2 * r ^ 2 + F r) :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) (fun r hr => (d1 r hr).continuousAt.continuousWithinAt)
      (fun r hr => (d1 r (sub hr)).hasDerivWithinAt) (fun r hr => (d2 r (sub hr)).hasDerivWithinAt)
      (fun r hr => by linarith [neg_abs_le (F'' r), hK r (sub hr)])
  have := cv.2 ⟨le_rfl, h01⟩ ⟨h01, le_rfl⟩ (by linarith [hp.2] : 0 ≤ 1 - p) hp.1 (by ring)
  simp only [smul_eq_mul] at this
  nlinarith [mul_nonneg hK0 (mul_nonneg (sq_nonneg (r₁ - r₀)) (sq_nonneg (2 * p - 1)))]

/-- The error of linear interpolation is at most `K h² / 8`. -/
theorem interp_error {F F' F'' : ℝ → ℝ} {r₀ r₁ K : ℝ} (h01 : r₀ ≤ r₁) (h1 : ∀ r ∈ Set.Icc r₀ r₁, HasDerivAt F (F' r) r)
    (h2 : ∀ r ∈ Set.Icc r₀ r₁, HasDerivAt F' (F'' r) r) (hK : ∀ r ∈ Set.Icc r₀ r₁, |F'' r| ≤ K) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) : |F ((1 - p) * r₀ + p * r₁) - ((1 - p) * F r₀ + p * F r₁)| ≤ K * (r₁ - r₀) ^ 2 / 8 := by
  rw [abs_le]
  have h := interp_upper h01 h1 h2 hK hp
  have h' := interp_upper (F := fun r => -F r) (F' := fun r => -F' r) (F'' := fun r => -F'' r) h01
    (fun r hr => (h1 r hr).neg) (fun r hr => (h2 r hr).neg) (fun r hr => by rw [abs_neg]; exact hK r hr) hp
  constructor <;> linarith

/-! ### Whole turns -/

open Classical in
/-- The indicator of the arc `[s, e]` on the circle of length `n`. -/
def arcInd (n : ℕ) (s e t : ℝ) : ℝ := if ∃ m : ℤ, s ≤ t + m * n ∧ t + m * n ≤ e then 1 else 0

/-- The sum of a string over whole turns. -/
def turns (n : ℕ) (M : ℕ) (x : ℤ → ℝ) (i : ℤ) : ℝ := ∑ m ∈ Finset.Icc (-(M : ℤ)) M, x (i % n + m * n)

theorem arcInd_add (n : ℕ) (s e t : ℝ) (k : ℤ) : arcInd n s e (t + k * n) = arcInd n s e t := by
  unfold arcInd
  congr 1
  refine propext ⟨?_, ?_⟩
  · rintro ⟨m, h⟩
    refine ⟨k + m, ?_⟩
    push_cast
    rwa [show t + ((k : ℝ) + m) * n = t + k * n + m * n by ring]
  · rintro ⟨m, h⟩
    refine ⟨m - k, ?_⟩
    push_cast
    rwa [show t + k * n + ((m : ℝ) - k) * n = t + m * n by ring]

theorem integral_step (u : ℝ) : ∫ τ in (0 : ℝ)..1, (Set.Iic u).indicator (fun _ => (1 : ℝ)) τ = H u := by
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one,
    Set.Ioc_inter_Iic, Real.volume_real_Ioc, sub_zero, max_comm]
  rfl

theorem intervalIntegrable_step (u : ℝ) : IntervalIntegrable ((Set.Iic u).indicator (fun _ => (1 : ℝ))) volume 0 1 :=
  (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr ((integrable_const (1 : ℝ)).indicator measurableSet_Iic)))

theorem arc_digit {n M : ℕ} (hn : 0 < n) {s e : ℝ} (hse : s ≤ e) (hen : e ≤ s + n) (hs : |s| + n ≤ M * n) (he : |e| + n ≤ M * n) (i : ℤ) :
    ∫ τ in (0 : ℝ)..1, arcInd n s e (i + τ) = turns n M (fun i => H (e - i) - H (s - i)) i := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set i₀ : ℤ := i % n with hi₀
  have a0 : (0 : ℝ) ≤ i₀ := by exact_mod_cast Int.emod_nonneg i (by omega)
  have a1 : (i₀ : ℝ) + 1 ≤ n := by exact_mod_cast Int.emod_lt_of_pos i (by omega : (0 : ℤ) < n)
  have e1 : ∀ τ : ℝ, arcInd n s e (i + τ) = arcInd n s e (i₀ + τ) := by
    intro τ
    rw [← arcInd_add n s e (i₀ + τ) (i / n)]
    congr 1
    have h : (i : ℝ) = ((i₀ + i / n * n : ℤ) : ℝ) := by
      congr 1; rw [hi₀]; linarith [Int.emod_add_mul_ediv i n]
    rw [h]; push_cast; ring
  simp_rw [e1]
  set g : ℤ → ℝ → ℝ := fun m τ => (Set.Iic (e - ((i₀ + m * n : ℤ) : ℝ))).indicator (fun _ => (1 : ℝ)) τ -
    (Set.Iic (s - ((i₀ + m * n : ℤ) : ℝ))).indicator (fun _ => (1 : ℝ)) τ with hg
  have gI : ∀ m : ℤ, IntervalIntegrable (g m) volume 0 1 := fun m =>
    (intervalIntegrable_step _).sub (intervalIntegrable_step _)
  have g1 : ∀ (m : ℤ) (τ : ℝ), g m τ = if s < i₀ + τ + m * n ∧ i₀ + τ + m * n ≤ e then 1 else 0 := by
    intro m τ
    simp only [hg, Set.indicator, Set.mem_Iic]
    push_cast
    have c1 : τ ≤ e - ((i₀ : ℝ) + m * n) ↔ (i₀ : ℝ) + τ + m * n ≤ e := by constructor <;> intro h <;> linarith
    have c2 : τ ≤ s - ((i₀ : ℝ) + m * n) ↔ ¬ (s < (i₀ : ℝ) + τ + m * n) := by rw [not_lt]; constructor <;> intro h <;> linarith
    simp only [c1, c2]
    by_cases A : (i₀ : ℝ) + τ + m * n ≤ e <;> by_cases B : s < (i₀ : ℝ) + τ + m * n
    · simp [A, B]
    · simp [A, B]
    · simp [A, B]
    · exact absurd (by linarith [not_lt.mp B]) A
  have key : ∫ τ in (0 : ℝ)..1, arcInd n s e (i₀ + τ) = ∫ τ in (0 : ℝ)..1, ∑ m ∈ Finset.Icc (-(M : ℤ)) M, g m τ := by
    refine intervalIntegral.integral_congr_ae ?_
    have hc : (Set.range fun m : ℤ => s - i₀ - m * n).Countable := Set.countable_range _
    filter_upwards [hc.ae_notMem volume] with τ hτ hτ'
    rw [Set.uIoc_of_le zero_le_one] at hτ'
    have ne : ∀ m : ℤ, (i₀ : ℝ) + τ + m * n ≠ s := fun m h => hτ ⟨m, by simp only; linarith⟩
    unfold arcInd
    simp only [g1]
    split_ifs with h
    · obtain ⟨m, hm1, hm2⟩ := h
      have hm1' : s < i₀ + τ + m * n := lt_of_le_of_ne hm1 (ne m).symm
      have hmem : m ∈ Finset.Icc (-(M : ℤ)) M := by
        rw [Finset.mem_Icc]
        constructor
        · by_contra hc
          have : ((m : ℤ) : ℝ) ≤ ((-M - 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : m ≤ -(M : ℤ) - 1)
          push_cast at this
          have := mul_le_mul_of_nonneg_right this hn'.le
          linarith [neg_abs_le s, hτ'.2]
        · by_contra hc
          have : ((M + 1 : ℤ) : ℝ) ≤ (m : ℤ) := by exact_mod_cast (by omega : (M : ℤ) + 1 ≤ m)
          push_cast at this
          have := mul_le_mul_of_nonneg_right this hn'.le
          linarith [le_abs_self e, hτ'.1]
      rw [Finset.sum_eq_single m]
      · rw [if_pos ⟨hm1', hm2⟩]
      · intro m' _ hne
        rw [if_neg]
        rintro ⟨h1, h2⟩
        rcases lt_or_gt_of_ne hne with h | h
        · have : (m' : ℝ) + 1 ≤ m := by exact_mod_cast h
          have := mul_le_mul_of_nonneg_right this hn'.le
          linarith
        · have : (m : ℝ) + 1 ≤ m' := by exact_mod_cast h
          have := mul_le_mul_of_nonneg_right this hn'.le
          linarith
      · exact fun h => absurd hmem h
    · symm
      refine Finset.sum_eq_zero fun m _ => if_neg ?_
      rintro ⟨h1, h2⟩
      exact h ⟨m, h1.le, h2⟩
  rw [key, intervalIntegral.integral_finsetSum fun m _ => gI m]
  unfold turns
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [hg]
  rw [intervalIntegral.integral_sub (intervalIntegrable_step _) (intervalIntegrable_step _), integral_step, integral_step]

theorem turns_dec {n M : ℕ} (hn : 0 < n) {x y E ρ dl rs : ℤ → ℝ} (h : ∀ i, x i = y i + (E i - E (i - 1)) + ρ i)
    (hE : ∀ i, |E i| ≤ dl i) (hρ : ∀ i, |ρ i| ≤ rs i) (h0 : ∀ i : ℤ, (M : ℤ) * n < |i| + n → E i = 0) :
    Tile.Dec n (turns n M x) (turns n M y) (turns n M dl) (turns n M rs) := by
  refine ⟨turns n M E, turns n M ρ, fun i => by simp [turns], fun i => ⟨?_, ?_, ?_⟩⟩
  · have key : turns n M E (i - 1) = ∑ m ∈ Finset.Icc (-(M : ℤ)) M, E (i % n + m * n - 1) := by
      have h1 := Int.emod_nonneg i (by omega : (n : ℤ) ≠ 0)
      have h2 := Int.emod_lt_of_pos i (by omega : (0 : ℤ) < n)
      have h3 := Int.emod_add_mul_ediv i n
      unfold turns
      by_cases h : i % n = 0
      · have e : (i - 1) % n = n - 1 := by
          rw [show i - 1 = (n - 1 : ℤ) + n * (i / n - 1) by linarith, Int.add_mul_emod_self_left]
          exact Int.emod_eq_of_lt (by omega) (by omega)
        rw [e, h]
        have t : ∀ N : ℕ, ∑ m ∈ Finset.Icc (-(N : ℤ)) N, E (n - 1 + m * n) + E (-(N * n) - 1) =
            ∑ m ∈ Finset.Icc (-(N : ℤ)) N, E (0 + m * n - 1) + E ((N + 1) * n - 1) := by
          intro N
          induction N with
          | zero => simp; ring_nf
          | succ N ih =>
            have ins : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
                insert (-((N : ℤ) + 1)) (insert ((N : ℤ) + 1) (Finset.Icc (-(N : ℤ)) N)) := by
              ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; push_cast; omega
            have n1 : (N : ℤ) + 1 ∉ Finset.Icc (-(N : ℤ)) N := by simp
            have n2 : -((N : ℤ) + 1) ∉ insert ((N : ℤ) + 1) (Finset.Icc (-(N : ℤ)) N) := by
              simp only [Finset.mem_insert, Finset.mem_Icc]; omega
            rw [ins, Finset.sum_insert n2, Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_insert n1]
            push_cast
            rw [show (n : ℤ) - 1 + -((N : ℤ) + 1) * n = -(N * n) - 1 by ring,
              show (n : ℤ) - 1 + ((N : ℤ) + 1) * n = (N + 1 + 1) * n - 1 by ring,
              show 0 + -((N : ℤ) + 1) * n - 1 = -((N + 1) * n) - 1 by ring,
              show 0 + ((N : ℤ) + 1) * n - 1 = (N + 1) * n - 1 by ring]
            linarith
        have hMn : (0 : ℤ) ≤ (M : ℤ) * n := by positivity
        have z1 : E (-((M : ℤ) * n) - 1) = 0 := h0 _ (by rw [abs_of_neg (by linarith)]; omega)
        have z2 : E (((M : ℤ) + 1) * n - 1) = 0 := h0 _ (by
          have e : ((M : ℤ) + 1) * n = M * n + n := by ring
          rw [e, abs_of_nonneg (by omega)]; omega)
        have := t M
        rw [z1, z2] at this
        linarith
      · have e : (i - 1) % n = i % n - 1 := by
          rw [show i - 1 = (i % n - 1 : ℤ) + n * (i / n) by linarith, Int.add_mul_emod_self_left]
          exact Int.emod_eq_of_lt (by omega) (by omega)
        rw [e]
        exact Finset.sum_congr rfl fun m _ => by congr 1; ring
    rw [key]
    unfold turns
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => h _
  · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => hE _)
  · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => hρ _)

end SigmaFifteen.Ends
