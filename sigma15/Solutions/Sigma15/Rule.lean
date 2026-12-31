import Solutions.Sigma15.Arcs
/-!
# The rule of `RULE.md` for the ends of arcs in a box (repaired forms, see findings 7 to 11 of `RESUME.md`)

The tail of an end `z` is `T x = mean (z - x)₊`; its digit `i` is `T i - T (i + 1)`.
Everything is for real inputs with inequalities as hypotheses.
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Rule
open MeasureTheory Finset Tile Ends Arcs

/-! ### From tails to digits -/

/-- **From errors of tails to `dl` and `rs`.** The error of the tail at the grid angle `x` counts from both sides; the mean error `δ` is released in the digit `j`. -/
theorem tails_dec {T T' : ℝ → ℝ} {δ κ₁ lo hi : ℝ} {κ : ℤ → ℝ} (h0 : ∀ x : ℤ, (x : ℝ) ≤ lo → T x - T' x = δ) (h1 : ∀ x : ℤ, hi ≤ x → T x - T' x = 0)
    (hκ : ∀ x : ℤ, lo < x → (x : ℝ) < hi → |T x - T' x| ≤ κ x ∧ |δ - (T x - T' x)| ≤ κ x) (hδ : |δ| ≤ κ₁)
    {j : ℤ} (hj : lo < j + 1) (hj' : (j : ℝ) < hi) :
    ∃ E ρ : ℤ → ℝ, ∀ i : ℤ, T i - T (i + 1) = (T' i - T' (i + 1)) + (E i - E (i - 1)) + ρ i ∧
      |E i| ≤ (if lo < i + 1 ∧ (i : ℝ) + 1 < hi then κ (i + 1) else 0) ∧ |ρ i| ≤ ers j κ₁ i := by
  refine ⟨fun i => if i + 1 ≤ j then δ - (T (i + 1) - T' (i + 1)) else -(T (i + 1) - T' (i + 1)), fun i => if i = j then δ else 0, fun i => ⟨?_, ?_, ?_⟩⟩
  · have e : ((i - 1 : ℤ) : ℝ) + 1 = i := by push_cast; ring
    simp only [e]
    rcases lt_trichotomy i j with h | h | h
    · rw [if_pos (by omega), if_pos (by omega), if_neg (by omega)]; ring
    · rw [if_neg (by omega), if_pos (by omega), if_pos h]; ring
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
  · have c : ((i + 1 : ℤ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
    beta_reduce
    split_ifs with h h' h'
    · have := (hκ (i + 1) (by rw [c]; exact h'.1) (by rw [c]; exact h'.2)).2
      rwa [c] at this
    · have h2 : (i : ℝ) + 1 ≤ lo := by
        by_contra hc
        have : ((i + 1 : ℤ) : ℝ) ≤ j := by exact_mod_cast h
        exact h' ⟨not_le.1 hc, by rw [c] at this; linarith⟩
      have := h0 (i + 1) (by rw [c]; exact h2)
      rw [c] at this
      rw [this]; simp
    · have := (hκ (i + 1) (by rw [c]; exact h'.1) (by rw [c]; exact h'.2)).1
      rw [c] at this
      rwa [abs_neg]
    · have h2 : hi ≤ (i : ℝ) + 1 := by
        by_contra hc
        have : ((j + 1 : ℤ) : ℝ) ≤ ((i + 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ i + 1)
        rw [c] at this; push_cast at this
        exact h' ⟨by linarith, not_le.1 hc⟩
      have := h1 (i + 1) (by rw [c]; exact h2)
      rw [c] at this
      rw [this]; simp
  · unfold ers
    beta_reduce
    split_ifs
    · exact hδ
    · simp

/-! ### Point 2: the chord error in the distance -/

/-- Two tangents of a convex function: `X`, `Y` are the secant minus the slope at the start, and the slope at the end minus the secant. -/
theorem tangents {I X Y p : ℝ} (h1 : I ≤ p * X) (h2 : I ≤ (1 - p) * Y) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    I ≤ X * Y / (X + Y) := by
  rcases (add_nonneg hX hY).eq_or_lt with h | h
  · have : X = 0 := by linarith
    rw [← h, div_zero]; simpa [this] using h1
  · rw [le_div_iff₀ h]
    nlinarith [mul_le_mul_of_nonneg_right h1 hY, mul_le_mul_of_nonneg_right h2 hX]

theorem tangents_mono {X Y X' Y' : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (h1 : X ≤ X') (h2 : Y ≤ Y') : X * Y / (X + Y) ≤ X' * Y' / (X' + Y') := by
  rcases (add_nonneg hX hY).eq_or_lt with h | h
  · rw [← h, div_zero]
    have := hX.trans h1; have := hY.trans h2
    positivity
  · rw [div_le_div_iff₀ h (by linarith)]
    nlinarith [mul_nonneg hX (sub_nonneg.2 h2), mul_nonneg hY (sub_nonneg.2 h1), mul_nonneg (mul_nonneg hX (hX.trans h1)) (sub_nonneg.2 h2),
      mul_nonneg (mul_nonneg hY (hY.trans h2)) (sub_nonneg.2 h1)]

/-- slope of the positive part -/
def st1 (u : ℝ) : ℝ := if 0 < u then 1 else 0

theorem isub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (f g : Ω → ℝ) (hf : Integrable (fun ω => f ω) μ) (hg : Integrable (fun ω => g ω) μ) :
    ∫ ω, (f ω - g ω) ∂μ = ∫ ω, f ω ∂μ - ∫ ω, g ω ∂μ := integral_sub hf hg

theorem chord_tangent {a b p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    chord a b p ≤ p * ((pp b - pp a) - (b - a) * st1 a) ∧ chord a b p ≤ (1 - p) * ((b - a) * st1 b - (pp b - pp a)) := by
  obtain ⟨h0, h1⟩ := hp
  have g1 := le_pp ((1 - p) * a + p * b)
  have g0 := pp_nonneg ((1 - p) * a + p * b)
  unfold chord st1
  constructor
  · split_ifs with h
    · rw [pp_of_nonneg h.le]; nlinarith
    · rw [pp_of_nonpos (not_lt.1 h)]; nlinarith
  · split_ifs with h
    · rw [pp_of_nonneg h.le]; nlinarith
    · rw [pp_of_nonpos (not_lt.1 h)]; nlinarith

section
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- mass that has passed -/
def Phi1 (a : Ω → ℝ) : ℝ := ∫ ω, st1 (a ω) ∂μ

theorem measurable_st1 : Measurable st1 := Measurable.ite measurableSet_Ioi measurable_const measurable_const
theorem st1_mem (u : ℝ) : 0 ≤ st1 u ∧ st1 u ≤ 1 := by unfold st1; split_ifs <;> norm_num

/-- **Point 2, repaired.** `a`, `b`: the end minus the grid angle at two distances; the travel `b - a` lies in `[t₀, t₁]`, `t₀ ≥ 0`, and has mean `τ`.
`A`, `B`: mass passed at the two distances, `s`: difference of the tails. For a negative travel exchange the two distances. -/
theorem gap_rule {a b : Ω → ℝ} (ha : Measurable a) (hb : Measurable b) {C t₀ t₁ p : ℝ} (hC : ∀ ω, |a ω| ≤ C) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (h0 : 0 ≤ t₀) (ht : ∀ ω, t₀ ≤ b ω - a ω ∧ b ω - a ω ≤ t₁) {s τ : ℝ} (hs : s = ∫ ω, pp (b ω) ∂μ - ∫ ω, pp (a ω) ∂μ)
    (hτ : τ = ∫ ω, (b ω - a ω) ∂μ) :
    let X := s - max (t₀ * Phi1 μ a) (τ - t₁ * (1 - Phi1 μ a))
    let Y := min (t₁ * Phi1 μ b) (τ - t₀ * (1 - Phi1 μ b)) - s
    ∫ ω, chord (a ω) (b ω) p ∂μ ≤ min (t₁ / 4) (X * Y / (X + Y)) := by
  intro X Y
  have bd : ∀ {g : Ω → ℝ} {K : ℝ}, Measurable g → (∀ ω, |g ω| ≤ K) → Integrable g μ := fun hg h =>
    Integrable.of_bound hg.aestronglyMeasurable _ (Filter.Eventually.of_forall h)
  have ht1 : ∀ ω, 0 ≤ b ω - a ω := fun ω => h0.trans (ht ω).1
  have ia := bd ha hC
  have ib : Integrable b μ := bd (K := C + t₁) hb fun ω => by
    have := abs_le.1 (hC ω); rw [abs_le]; constructor <;> linarith [(ht ω).1, (ht ω).2]
  have i1 : Integrable (fun ω => pp (a ω)) μ := by simpa using integrable_pp μ ia 0
  have i2 : Integrable (fun ω => pp (b ω)) μ := by simpa using integrable_pp μ ib 0
  have dm : Measurable fun ω => b ω - a ω := hb.sub ha
  have sb : ∀ u : Ω → ℝ, Measurable u → Integrable (fun ω => st1 (u ω)) μ := fun u hu =>
    bd (K := 1) (measurable_st1.comp hu) fun ω => by rw [abs_of_nonneg (st1_mem _).1]; exact (st1_mem _).2
  have ts : ∀ u : Ω → ℝ, Measurable u → Integrable (fun ω => (b ω - a ω) * st1 (u ω)) μ := fun u hu =>
    bd (K := t₁) (dm.mul (measurable_st1.comp hu)) fun ω => by
      have := st1_mem (u ω)
      rw [abs_of_nonneg (mul_nonneg (ht1 ω) this.1)]; nlinarith [ht1 ω, (ht ω).2]
  have ii : Integrable (fun ω => chord (a ω) (b ω) p) μ := by
    have h1 := ((integrable_pp μ ((ia.const_mul (1 - p)).add (ib.const_mul p)) 0))
    simp only [Pi.add_apply, sub_zero] at h1
    exact ((i1.const_mul (1 - p)).add (i2.const_mul p)).sub h1
  -- the slopes at the two ends and their bounds
  have lo : ∀ u : Ω → ℝ, Measurable u → t₀ * Phi1 μ u ≤ ∫ ω, (b ω - a ω) * st1 (u ω) ∂μ ∧
      ∫ ω, (b ω - a ω) * st1 (u ω) ∂μ ≤ t₁ * Phi1 μ u ∧ τ - t₁ * (1 - Phi1 μ u) ≤ ∫ ω, (b ω - a ω) * st1 (u ω) ∂μ ∧
      ∫ ω, (b ω - a ω) * st1 (u ω) ∂μ ≤ τ - t₀ * (1 - Phi1 μ u) := by
    intro u hu
    have e : ∀ t : ℝ, τ - t * (1 - Phi1 μ u) = ∫ ω, ((b ω - a ω) - (t - t * st1 (u ω))) ∂μ := fun t => by
      rw [isub (fun ω => b ω - a ω) (fun ω => t - t * st1 (u ω)) (ib.sub ia) ((integrable_const t).sub ((sb u hu).const_mul t)),
        isub (fun _ => t) (fun ω => t * st1 (u ω)) (integrable_const t) ((sb u hu).const_mul t), integral_const_mul, hτ]
      simp [Phi1]; ring
    have j : ∀ t : ℝ, Integrable (fun ω => (b ω - a ω) - (t - t * st1 (u ω))) μ := fun t =>
      (ib.sub ia).sub ((integrable_const t).sub ((sb u hu).const_mul t))
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Phi1, ← integral_const_mul]
      exact integral_mono ((sb u hu).const_mul _) (ts u hu) fun ω => mul_le_mul_of_nonneg_right (ht ω).1 (st1_mem _).1
    · rw [Phi1, ← integral_const_mul]
      exact integral_mono (ts u hu) ((sb u hu).const_mul _) fun ω => mul_le_mul_of_nonneg_right (ht ω).2 (st1_mem _).1
    · rw [e]
      exact integral_mono (j _) (ts u hu) fun ω => by
        have := mul_nonneg (sub_nonneg.2 (ht ω).2) (sub_nonneg.2 (st1_mem (u ω)).2); beta_reduce; linarith
    · rw [e]
      exact integral_mono (ts u hu) (j _) fun ω => by
        have := mul_nonneg (sub_nonneg.2 (ht ω).1) (sub_nonneg.2 (st1_mem (u ω)).2); beta_reduce; linarith
  obtain ⟨a1, -, a3, -⟩ := lo a ha
  obtain ⟨-, b2, -, b4⟩ := lo b hb
  have k1 : Integrable (fun ω => (pp (b ω) - pp (a ω)) - (b ω - a ω) * st1 (a ω)) μ := (i2.sub i1).sub (ts a ha)
  have k2 : Integrable (fun ω => (b ω - a ω) * st1 (b ω) - (pp (b ω) - pp (a ω))) μ := (ts b hb).sub (i2.sub i1)
  have e1 : ∫ ω, ((pp (b ω) - pp (a ω)) - (b ω - a ω) * st1 (a ω)) ∂μ = s - ∫ ω, (b ω - a ω) * st1 (a ω) ∂μ := by
    rw [isub (fun ω => pp (b ω) - pp (a ω)) (fun ω => (b ω - a ω) * st1 (a ω)) (i2.sub i1) (ts a ha), isub _ _ i2 i1, hs]
  have e2 : ∫ ω, ((b ω - a ω) * st1 (b ω) - (pp (b ω) - pp (a ω))) ∂μ = (∫ ω, (b ω - a ω) * st1 (b ω) ∂μ) - s := by
    rw [isub (fun ω => (b ω - a ω) * st1 (b ω)) (fun ω => pp (b ω) - pp (a ω)) (ts b hb) (i2.sub i1), isub (fun ω => pp (b ω)) _ i2 i1, hs]
  have c1 : ∫ ω, chord (a ω) (b ω) p ∂μ ≤ p * (s - ∫ ω, (b ω - a ω) * st1 (a ω) ∂μ) := by
    rw [← e1, ← integral_const_mul]; exact integral_mono ii (k1.const_mul p) fun ω => (chord_tangent hp).1
  have c2 : ∫ ω, chord (a ω) (b ω) p ∂μ ≤ (1 - p) * ((∫ ω, (b ω - a ω) * st1 (b ω) ∂μ) - s) := by
    rw [← e2, ← integral_const_mul]; exact integral_mono ii (k2.const_mul (1 - p)) fun ω => (chord_tangent hp).2
  have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have x0 : 0 ≤ s - ∫ ω, (b ω - a ω) * st1 (a ω) ∂μ := by
    rw [← e1]; exact integral_nonneg fun ω => by
      have h1 := (chord_tangent (a := a ω) (b := b ω) h11).1; have h2 := chord_nonneg (a := a ω) (b := b ω) h11; beta_reduce; simp only [Pi.zero_apply]; linarith
  have y0 : 0 ≤ (∫ ω, (b ω - a ω) * st1 (b ω) ∂μ) - s := by
    rw [← e2]; exact integral_nonneg fun ω => by
      have h1 := (chord_tangent (a := a ω) (b := b ω) h01).2; have h2 := chord_nonneg (a := a ω) (b := b ω) h01; beta_reduce; simp only [Pi.zero_apply]; linarith
  refine le_min ?_ ((tangents c1 c2 x0 y0).trans (tangents_mono x0 y0 ?_ ?_))
  · have : ∀ ω, chord (a ω) (b ω) p ≤ t₁ / 4 := fun ω => by
      have h := chord_le (a := a ω) (b := b ω) hp
      rw [abs_of_nonneg (ht1 ω)] at h
      have q : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
      nlinarith [ht1 ω, (ht ω).2, mul_nonneg hp.1 (sub_nonneg.2 hp.2)]
    simpa using integral_mono ii (integrable_const (t₁ / 4)) this
  · exact sub_le_sub_left (max_le a1 a3) _
  · exact sub_le_sub_right (le_min b2 b4) _

/-- Point 2 without a sign of the travel: `V / 2` for a travel of at most `2 V`. -/
theorem gap_quarter {a b : Ω → ℝ} {t p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (ht : ∀ ω, |b ω - a ω| ≤ t) (hi : Integrable (fun ω => chord (a ω) (b ω) p) μ) :
    ∫ ω, chord (a ω) (b ω) p ∂μ ≤ t / 4 := by
  have : ∀ ω, chord (a ω) (b ω) p ≤ t / 4 := fun ω => by
    have q : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
    nlinarith [chord_le (a := a ω) (b := b ω) hp, ht ω, abs_nonneg (b ω - a ω), mul_nonneg hp.1 (sub_nonneg.2 hp.2)]
  simpa using integral_mono hi (integrable_const (t / 4)) this

/-! ### Point 5: the range of a digit -/

theorem H_mem (u : ℝ) : 0 ≤ H u ∧ H u ≤ 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
theorem H_mono {u v : ℝ} (h : u ≤ v) : H u ≤ H v := max_le_max le_rfl (min_le_min le_rfl h)
theorem continuous_H : Continuous H := continuous_const.max (continuous_const.min continuous_id)
theorem H_lip (u v : ℝ) : |H u - H v| ≤ |u - v| := by
  unfold H
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]

theorem integrable_H {u : Ω → ℝ} (hu : Measurable u) : Integrable (fun ω => H (u ω)) μ :=
  Integrable.of_bound (continuous_H.measurable.comp hu).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_of_nonneg (H_mem _).1]; exact (H_mem _).2)

/-- **Point 5**: between two distances the digit of an end that travels in one direction lies between the two digits, up to the deviation of the end. -/
theorem digit_between {z z₀ z₁ : Ω → ℝ} (hz : Measurable z) (h₀ : Measurable z₀) (h₁ : Measurable z₁) {p κ : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hd : ∀ ω, |z ω - ((1 - p) * z₀ ω + p * z₁ ω)| ≤ κ) (hs : (∀ ω, z₀ ω ≤ z₁ ω) ∨ ∀ ω, z₁ ω ≤ z₀ ω) (i : ℤ) :
    min (dgt μ z₀ i) (dgt μ z₁ i) - κ ≤ dgt μ z i ∧ dgt μ z i ≤ max (dgt μ z₀ i) (dgt μ z₁ i) + κ := by
  have g : ∀ {u v : Ω → ℝ}, Measurable u → Measurable v → (∀ ω, H (u ω - i) ≤ H (v ω - i) + κ) → dgt μ u i ≤ dgt μ v i + κ := by
    intro u v hu hv h
    have := integral_mono (integrable_H μ (hu.sub_const (i : ℝ))) ((integrable_H μ (hv.sub_const (i : ℝ))).add (integrable_const κ)) h
    simpa [dgt, integral_add (integrable_H μ (hv.sub_const (i : ℝ))) (integrable_const κ)] using this
  obtain ⟨p0, p1⟩ := hp
  have key : ∀ {u v : Ω → ℝ}, Measurable u → Measurable v → (∀ ω, u ω ≤ v ω) → (∀ ω, u ω - κ ≤ z ω ∧ z ω ≤ v ω + κ) →
      dgt μ u i ≤ dgt μ z i + κ ∧ dgt μ z i ≤ dgt μ v i + κ := by
    intro u v hu hv _ h
    have hκ : 0 ≤ κ := (abs_nonneg _).trans (hd (Classical.choice (μ.nonempty_of_neZero)))
    constructor
    · refine g hu hz fun ω => ?_
      have h1 := H_mono (show u ω - i ≤ (z ω - i) + κ by linarith [(h ω).1])
      have h2 := abs_le.1 (H_lip ((z ω - i) + κ) (z ω - i))
      rw [add_sub_cancel_left, abs_of_nonneg hκ] at h2; linarith [h2.2]
    · refine g hz hv fun ω => ?_
      have h1 := H_mono (show z ω - i ≤ (v ω - i) + κ by linarith [(h ω).2])
      have h2 := abs_le.1 (H_lip ((v ω - i) + κ) (v ω - i))
      rw [add_sub_cancel_left, abs_of_nonneg hκ] at h2; linarith [h2.2]
  rcases hs with hs | hs
  · have := key h₀ h₁ hs fun ω => by have := abs_le.1 (hd ω); constructor <;> nlinarith [hs ω]
    exact ⟨by linarith [min_le_left (dgt μ z₀ i) (dgt μ z₁ i)], by linarith [le_max_right (dgt μ z₀ i) (dgt μ z₁ i)]⟩
  · have := key h₁ h₀ hs fun ω => by have := abs_le.1 (hd ω); constructor <;> nlinarith [hs ω]
    exact ⟨by linarith [min_le_right (dgt μ z₀ i) (dgt μ z₁ i)], by linarith [le_max_left (dgt μ z₀ i) (dgt μ z₁ i)]⟩

/-- Point 5 without a sign of the travel. -/
theorem digit_near {z z' : Ω → ℝ} (hz : Measurable z) (hz' : Measurable z') {κ : ℝ} (hd : ∀ ω, |z ω - z' ω| ≤ κ) (i : ℤ) :
    |dgt μ z i - dgt μ z' i| ≤ κ := by
  unfold dgt
  rw [← integral_sub (integrable_H μ (hz.sub_const _)) (integrable_H μ (hz'.sub_const _))]
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun ω => H (z ω - i) - H (z' ω - i)) (C := κ)
    (Filter.Eventually.of_forall fun ω => (H_lip _ _).trans (by rw [sub_sub_sub_cancel_right]; exact hd ω))
  simpa using this

/-! ### The rule of a box with a tangency -/

/-- the length of the arc `[s, e]` after `x` -/
def al (s e x : ℝ) : ℝ := pp (e - x) - pp (s - x)

/-- An angle that has passed both ends sees the change of the length, up to twice the deviation of the ends. -/
theorem al_dev {s e s' e' M : ℝ} (h : s ≤ e) (h' : s' ≤ e') (hs : |s' - s| ≤ M) (he : |e' - e| ≤ M) (hl : |(e' - s') - (e - s)| ≤ M) (x : ℝ) :
    |al s' e' x - al s e x| ≤ M ∧ |((e' - s') - (e - s)) - (al s' e' x - al s e x)| ≤ M := by
  obtain ⟨a1, a2⟩ := abs_le.1 hs
  obtain ⟨b1, b2⟩ := abs_le.1 he
  obtain ⟨c1, c2⟩ := abs_le.1 hl
  unfold al pp
  rcases max_cases (e' - x) 0 with h1 | h1 <;> rcases max_cases (s' - x) 0 with h2 | h2 <;> rcases max_cases (e - x) 0 with h3 | h3 <;>
    rcases max_cases (s - x) 0 with h4 | h4 <;> rw [h1.1, h2.1, h3.1, h4.1, abs_le, abs_le] <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- the chord error of an arc whose ends move linearly by at most `t` -/
theorem al_chord {s₀ s₁ e₀ e₁ t p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hs : |s₁ - s₀| ≤ t) (he : |e₁ - e₀| ≤ t) (x : ℝ) :
    |((1 - p) * al s₀ e₀ x + p * al s₁ e₁ x) - al ((1 - p) * s₀ + p * s₁) ((1 - p) * e₀ + p * e₁) x| ≤ t / 4 := by
  have q : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have q0 : 0 ≤ p * (1 - p) := mul_nonneg hp.1 (sub_nonneg.2 hp.2)
  have c : ∀ {a b : ℝ}, |b - a| ≤ t → 0 ≤ chord (a - x) (b - x) p ∧ chord (a - x) (b - x) p ≤ t / 4 := fun {a b} h => by
    have := chord_le (a := a - x) (b := b - x) hp
    rw [sub_sub_sub_cancel_right] at this
    exact ⟨chord_nonneg hp, by nlinarith [abs_nonneg (b - a)]⟩
  have e : ((1 - p) * al s₀ e₀ x + p * al s₁ e₁ x) - al ((1 - p) * s₀ + p * s₁) ((1 - p) * e₀ + p * e₁) x =
      chord (e₀ - x) (e₁ - x) p - chord (s₀ - x) (s₁ - x) p := by
    unfold al chord
    rw [show (1 - p) * (e₀ - x) + p * (e₁ - x) = (1 - p) * e₀ + p * e₁ - x by ring,
      show (1 - p) * (s₀ - x) + p * (s₁ - x) = (1 - p) * s₀ + p * s₁ - x by ring]; ring
  rw [e, abs_le]
  constructor <;> linarith [(c hs).1, (c hs).2, (c he).1, (c he).2]

/-- **The rule of a box with a tangency**: `s`, `e` the ends of the arc, `s₀, e₀, s₁, e₁` those of the center at the two nodes, `d` bounds the deviation of the
ends and of the length from the chord, `l` the deviation of the mean length, `t` the travel of the center's ends. An empty arc is a point. -/
theorem sing_dec {s e : Ω → ℝ} (hs : Measurable s) (he : Measurable e) (hse : ∀ ω, s ω ≤ e ω) {s₀ s₁ e₀ e₁ p d l t lo hi : ℝ}
    (h0 : s₀ ≤ e₀) (h1 : s₁ ≤ e₁) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hd : ∀ ω, |s ω - ((1 - p) * s₀ + p * s₁)| ≤ d ∧ |e ω - ((1 - p) * e₀ + p * e₁)| ≤ d ∧
      |(e ω - s ω) - (((1 - p) * e₀ + p * e₁) - ((1 - p) * s₀ + p * s₁))| ≤ d)
    (hl : |∫ ω, ((e ω - s ω) - (((1 - p) * e₀ + p * e₁) - ((1 - p) * s₀ + p * s₁))) ∂μ| ≤ l)
    (ht : |s₁ - s₀| ≤ t ∧ |e₁ - e₀| ≤ t) (hr : ∀ ω, lo ≤ s ω ∧ e ω ≤ hi) (hr0 : lo ≤ s₀ ∧ e₀ ≤ hi) (hr1 : lo ≤ s₁ ∧ e₁ ≤ hi)
    {j : ℤ} (hj : lo < j + 1) (hj' : (j : ℝ) < hi) :
    ∃ E ρ : ℤ → ℝ, ∀ i : ℤ, dgt μ e i - dgt μ s i =
      ((1 - p) * (H (e₀ - i) - H (s₀ - i)) + p * (H (e₁ - i) - H (s₁ - i))) + (E i - E (i - 1)) + ρ i ∧
      |E i| ≤ (if lo < i + 1 ∧ (i : ℝ) + 1 < hi then d + t / 4 else 0) ∧ |ρ i| ≤ ers j l i := by
  have p0 := hp.1
  have p1 : 0 ≤ 1 - p := sub_nonneg.2 hp.2
  have is : Integrable s μ := Integrable.of_mem_Icc lo hi hs.aemeasurable (Filter.Eventually.of_forall fun ω => ⟨(hr ω).1, (hse ω).trans (hr ω).2⟩)
  have ie : Integrable e μ := Integrable.of_mem_Icc lo hi he.aemeasurable (Filter.Eventually.of_forall fun ω => ⟨(hr ω).1.trans (hse ω), (hr ω).2⟩)
  have ia : ∀ x, Integrable (fun ω => al (s ω) (e ω) x) μ := fun x => (integrable_pp μ ie x).sub (integrable_pp μ is x)
  obtain ⟨c, hc⟩ : ∃ c, c = (1 - p) * s₀ + p * s₁ := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c', c' = (1 - p) * e₀ + p * e₁ := ⟨_, rfl⟩
  have hcc : c ≤ c' := by rw [hc, hc']; nlinarith
  obtain ⟨T', hT'⟩ : ∃ T' : ℝ → ℝ, T' = fun x => (1 - p) * al s₀ e₀ x + p * al s₁ e₁ x := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ → ℝ, T = fun x => ∫ ω, al (s ω) (e ω) x ∂μ := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ∫ ω, ((e ω - s ω) - (c' - c)) ∂μ := ⟨_, rfl⟩
  have bd : ∀ g : Ω → ℝ, (∀ ω, |g ω| ≤ d) → |∫ ω, g ω ∂μ| ≤ d := fun g hg => by
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := g) (C := d) (Filter.Eventually.of_forall hg)
  have dev : ∀ ω x, _ := fun ω x => al_dev (M := d) hcc (hse ω) (by rw [hc]; exact (hd ω).1) (by rw [hc']; exact (hd ω).2.1) (by rw [hc, hc']; exact (hd ω).2.2) x
  have D1 : ∀ x, |T x - al c c' x| ≤ d := fun x => by
    have : T x - al c c' x = ∫ ω, (al (s ω) (e ω) x - al c c' x) ∂μ := by
      rw [integral_sub (ia x) (integrable_const _), hT]; simp
    rw [this]; exact bd _ fun ω => (dev ω x).1
  have D2 : ∀ x, |δ - (T x - al c c' x)| ≤ d := fun x => by
    have : δ - (T x - al c c' x) = ∫ ω, (((e ω - s ω) - (c' - c)) - (al (s ω) (e ω) x - al c c' x)) ∂μ := by
      rw [isub (fun ω => (e ω - s ω) - (c' - c)) (fun ω => al (s ω) (e ω) x - al c c' x) ((ie.sub is).sub (integrable_const _)) ((ia x).sub (integrable_const _)), integral_sub (ia x) (integrable_const _), hT, hδ]; simp
    rw [this]; exact bd _ fun ω => (dev ω x).2
  have C := fun x => abs_le.1 (al_chord hp ht.1 ht.2 x)
  simp only [← hc, ← hc'] at C hl
  have low : ∀ {u v x : ℝ}, x ≤ u → u ≤ v → al u v x = v - u := fun h h' => by
    unfold al; rw [pp_of_nonneg (by linarith), pp_of_nonneg (by linarith)]; ring
  have high : ∀ {u v x : ℝ}, v ≤ x → u ≤ v → al u v x = 0 := fun h h' => by
    unfold al; rw [pp_of_nonpos (by linarith), pp_of_nonpos (by linarith)]; ring
  obtain ⟨E, ρ, h⟩ := tails_dec (T := T) (T' := T') (δ := δ) (κ₁ := l) (lo := lo) (hi := hi) (κ := fun _ => d + t / 4)
    (fun x hx => by
      have : ∀ ω, al (s ω) (e ω) x = e ω - s ω := fun ω => low (hx.trans (hr ω).1) (hse ω)
      rw [hT, hT', hδ, isub (fun ω => e ω - s ω) (fun _ => c' - c) (ie.sub is) (integrable_const _)]
      simp only [this]
      rw [low (hx.trans hr0.1) h0, low (hx.trans hr1.1) h1, hc, hc']; simp; ring)
    (fun x hx => by
      have : ∀ ω, al (s ω) (e ω) x = 0 := fun ω => high ((hr ω).2.trans hx) (hse ω)
      rw [hT, hT']
      simp only [this]
      rw [high (hr0.2.trans hx) h0, high (hr1.2.trans hx) h1]; simp)
    (fun x _ _ => by
      have a1 := abs_le.1 (D1 x); have a2 := abs_le.1 (D2 x); have a3 := C x
      rw [hT']; beta_reduce
      constructor <;> rw [abs_le] <;> constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2])
    (by rw [hδ]; exact hl) hj hj'
  refine ⟨E, ρ, fun i => ⟨?_, (h i).2.1, (h i).2.2⟩⟩
  have h1 := (h i).1
  have eH : ∀ u v : ℝ, H (v - i) - H (u - i) = al u v i - al u v (i + 1) := fun u v => by
    rw [H_eq, H_eq]; unfold al; rw [sub_sub, sub_sub]; ring
  have eT : dgt μ e i - dgt μ s i = T i - T (i + 1) := by
    unfold dgt
    rw [← integral_sub (integrable_H μ (he.sub_const _)) (integrable_H μ (hs.sub_const _)), hT]
    beta_reduce
    rw [← integral_sub (ia _) (ia _)]
    simp only [eH]
  rw [eT, h1, eH, eH, hT']; ring_nf
end

/-! ### Boxes, nodes, runs -/

theorem Dec.sum {ι : Type*} {n : ℕ} (I : Finset ι) (c : ι → ℝ) (hc : ∀ i ∈ I, 0 ≤ c i) {a A dl rs : ι → ℤ → ℝ} (h : ∀ i ∈ I, Dec n (a i) (A i) (dl i) (rs i)) :
    Dec n (fun k => ∑ i ∈ I, c i * a i k) (fun k => ∑ i ∈ I, c i * A i k) (fun k => ∑ i ∈ I, c i * dl i k) (fun k => ∑ i ∈ I, c i * rs i k) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, fun _ => 0, fun _ => rfl, fun _ => by simp⟩
  | insert i I hi ih =>
    have h1 := (h i (mem_insert_self _ _)).smul (c i)
    rw [abs_of_nonneg (hc i (mem_insert_self _ _))] at h1
    simp only [sum_insert hi]
    exact h1.add (ih (fun k hk => hc k (mem_insert_of_mem hk)) fun k hk => h k (mem_insert_of_mem hk))

/-- between two nodes -/
def lerp (s : ℝ) (A B : ℤ → ℝ) (i : ℤ) : ℝ := (1 - s) * A i + s * B i

theorem Dec.lerp {n : ℕ} {a A b B dl rs : ℤ → ℝ} (h : Dec n a A dl rs) (h' : Dec n b B dl rs) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Dec n (Rule.lerp s a b) (Rule.lerp s A B) dl rs := by
  have := (h.smul (1 - s)).add (h'.smul s)
  rw [abs_of_nonneg (sub_nonneg.2 hs.2), abs_of_nonneg hs.1] at this
  exact this.mono (fun i => by linarith) fun i => by linarith

/-- **Point 6**: `P` sub-intervals of the cell of distances. `h1` is the rule on one sub-interval, `h2` compares the nodes with the interpolation over the
whole cell (partial sums, restarted where a run ends: see `Dec.runs`). -/
theorem Dec.nodes {n P : ℕ} (hP : 0 < P) {a : ℤ → ℝ} {N : ℕ → ℤ → ℝ} {dl rs dl' rs' : ℤ → ℝ} {j : ℕ} (hj : j < P) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (h1 : Dec n a (Rule.lerp s (N j) (N (j + 1))) dl rs) (h2 : ∀ k ≤ P, Dec n (N k) (Rule.lerp (k / P) (N 0) (N P)) dl' rs') :
    Dec n a (Rule.lerp ((j + s) / P) (N 0) (N P)) (fun i => dl i + dl' i) (fun i => rs i + rs' i) := by
  have h := h1.trans (Dec.lerp (h2 j hj.le) (h2 (j + 1) hj) hs)
  have hP' : (P : ℝ) ≠ 0 := by positivity
  refine cast (congrArg (fun A => Dec n a A _ _) (funext fun i => ?_)) h
  unfold Rule.lerp; push_cast; field_simp; ring

/-- Partial sums `E` that are set to `0` at the tiles `i` with `z i`; there the total is released. -/
theorem Dec.runs {n : ℕ} {a A E : ℤ → ℝ} (z : ℤ → Prop) [DecidablePred z] (hz : ∀ i, z (i + n) ↔ z i) (hE : ∀ i, E (i + n) = E i)
    (h : ∀ i, E i = (if z (i - 1) then 0 else E (i - 1)) + (a i - A i)) :
    Dec n a A (fun i => if z i then 0 else |E i|) (fun i => if z i then |E i| else 0) := by
  refine ⟨fun i => if z i then 0 else E i, fun i => if z i then E i else 0, fun i => by simp only [hz, hE], fun i => ⟨?_, ?_, ?_⟩⟩
  · have := h i; beta_reduce; split_ifs at * <;> linarith
  · beta_reduce; split_ifs <;> simp
  · beta_reduce; split_ifs <;> simp

/-! ### The end of an arc from a model: `del` -/

/-- A root near `m`: `g` is increasing with slope at least `γ` on `[m - δ, m + δ]` and small at `m`. -/
theorem root_near {g g' : ℝ → ℝ} {m γ δ : ℝ} (hδ : 0 ≤ δ) (hg : ∀ x ∈ Set.Icc (m - δ) (m + δ), HasDerivAt g (g' x) x)
    (h' : ∀ x ∈ Set.Icc (m - δ) (m + δ), γ ≤ g' x) (hm : |g m| ≤ γ * δ) : ∃ x ∈ Set.Icc (m - δ) (m + δ), g x = 0 := by
  have c : ContinuousOn g (Set.Icc (m - δ) (m + δ)) := fun x hx => (hg x hx).continuousAt.continuousWithinAt
  have mv : ∀ {x y : ℝ}, x ∈ Set.Icc (m - δ) (m + δ) → y ∈ Set.Icc (m - δ) (m + δ) → x ≤ y → γ * (y - x) ≤ g y - g x := fun {x y} hx hy hxy => by
    refine (convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv c (fun z hz => ?_) (fun z hz => ?_) x hx y hy hxy
    · exact (hg z (interior_subset hz)).differentiableAt.differentiableWithinAt
    · rw [(hg z (interior_subset hz)).deriv]; exact h' z (interior_subset hz)
  have a1 := mv (x := m - δ) (y := m) ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have a2 := mv (x := m) (y := m + δ) ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  obtain ⟨b1, b2⟩ := abs_le.1 hm
  obtain ⟨x, hx, h⟩ := intermediate_value_Icc (show m - δ ≤ m + δ by linarith) c (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by linarith, by linarith⟩)
  exact ⟨x, hx, h⟩

end SigmaFifteen.Rule
