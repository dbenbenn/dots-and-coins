import Solutions.Sigma14.PartH0
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-!
# The circle sums by whole arcs: one piece, in real numbers
-/
set_option autoImplicit false
namespace SigmaFourteen.PartH
open MeasureTheory Set

lemma box_of_near {y Q : PQ} {ρ : ℝ} (h : nsq (y - Q) ≤ ρ ^ 2) (hρ : 0 ≤ ρ) : |y.1 - Q.1| ≤ ρ ∧ |y.2 - Q.2| ≤ ρ / √3 := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have h33 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  simp only [nsq, Prod.fst_sub, Prod.snd_sub] at h
  constructor
  · exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (y.2 - Q.2)]) hρ
  · have : (y.2 - Q.2) ^ 2 ≤ (ρ / √3) ^ 2 := by
      rw [div_pow, h33, le_div_iff₀ (by norm_num)]; nlinarith [sq_nonneg (y.1 - Q.1)]
    exact abs_le_of_sq_le_sq this (by positivity)

lemma int_aff {c s σ : ℝ} (hσ : σ ^ 2 = 1) (o : PQ) (α0 β1 β2 r a b : ℝ) :
    ∫ α in a..b, (α0 + β1 * (Lm c s σ (circ r α) + o).1 + β2 * (Lm c s σ (circ r α) + o).2) =
      (α0 + β1 * o.1 + β2 * o.2) * (b - a) + σ / √3 *
        (3 * β1 * ((Lm c s σ (circ r b)).2 - (Lm c s σ (circ r a)).2) - β2 * ((Lm c s σ (circ r b)).1 - (Lm c s σ (circ r a)).1)) := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have h33 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hfun : (fun α => α0 + β1 * (Lm c s σ (circ r α) + o).1 + β2 * (Lm c s σ (circ r α) + o).2) =
      fun α => (α0 + β1 * o.1 + β2 * o.2) + ((β1 * c + β2 * s) * r * Real.cos α + (σ * (c * β2 - 3 * s * β1) / √3 * r) * Real.sin α) := by
    funext α; simp only [Lm, circ, Prod.fst_add, Prod.snd_add]; field_simp; ring
  rw [hfun]
  have c1 : ∀ k : ℝ, IntervalIntegrable (fun α => k * Real.cos α) volume a b := fun k => (by fun_prop : Continuous fun α => k * Real.cos α).intervalIntegrable _ _
  have c2 : ∀ k : ℝ, IntervalIntegrable (fun α => k * Real.sin α) volume a b := fun k => (by fun_prop : Continuous fun α => k * Real.sin α).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (by simp) ((c1 _).add (c2 _)), intervalIntegral.integral_add (c1 _) (c2 _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_cos, integral_sin]
  simp only [intervalIntegral.integral_const, smul_eq_mul, Lm, circ]
  field_simp
  linear_combination (r * (β1 * c + β2 * s) * (Real.sin b - Real.sin a)) * h33
    - 3 * r * (β1 * c + β2 * s) * (Real.sin b - Real.sin a) * hσ


/-- **one piece**: the arc `[a, a+Δ]` of the circle of radius `r` lies, after the isometry `x ↦ L x + o`, in the box `|x₁-c₁| ≤ Hp`, `|x₂-c₂| ≤ Hq` on which
`f ≤ α0 + β₁ x₁ + β₂ x₂`, as soon as the two ends of the arc of radius `r0` lie in the box shrunk by `ρ` -/
theorem piece_real {f : PQ → ℝ} {c s σ : ℝ} (hcs : c ^ 2 + 3 * s ^ 2 = 1) (hσ : σ ^ 2 = 1) (o : PQ)
    (hsym : ∀ x, f (Lm c s σ x + o) = f x) {r r0 a Δ : ℝ}
    (hint : IntervalIntegrable (fun α => f (circ r α)) volume a (a + Δ))
    (α0 β1 β2 Hp Hq c1 c2 ρ : ℝ)
    (hbox : ∀ x : PQ, |x.1 - c1| ≤ Hp → |x.2 - c2| ≤ Hq → f x ≤ α0 + β1 * x.1 + β2 * x.2)
    (h0 : 0 < Δ) (h2 : Δ ≤ 2) (hr0 : 0 < r0) (hρ : |r - r0| + r0 * Δ ^ 2 / 8 ≤ ρ)
    (hPa1 : |(Lm c s σ (circ r0 a) + o).1 - c1| ≤ Hp - ρ) (hPa2 : |(Lm c s σ (circ r0 a) + o).2 - c2| ≤ Hq - ρ / √3)
    (hPb1 : |(Lm c s σ (circ r0 (a + Δ)) + o).1 - c1| ≤ Hp - ρ) (hPb2 : |(Lm c s σ (circ r0 (a + Δ)) + o).2 - c2| ≤ Hq - ρ / √3) :
    ∫ α in a..(a + Δ), f (circ r α) ≤ (α0 + β1 * o.1 + β2 * o.2) * Δ + σ / √3 *
      (3 * β1 * ((Lm c s σ (circ r (a + Δ))).2 - (Lm c s σ (circ r a)).2) - β2 * ((Lm c s σ (circ r (a + Δ))).1 - (Lm c s σ (circ r a)).1)) := by
  have hρ0 : 0 ≤ ρ := le_trans (by positivity) hρ
  have hI := int_aff (c := c) (s := s) hσ o α0 β1 β2 r a (a + Δ)
  have hg : IntervalIntegrable (fun α => α0 + β1 * (Lm c s σ (circ r α) + o).1 + β2 * (Lm c s σ (circ r α) + o).2) volume a (a + Δ) := by
    apply Continuous.intervalIntegrable
    simp only [Lm, circ, Prod.fst_add, Prod.snd_add]
    fun_prop
  have := intervalIntegral.integral_mono_on (by linarith : a ≤ a + Δ) hint hg (fun α hα => by
    obtain ⟨lam, hl0, hl1, hn⟩ := near_chord (r := r) (r0 := r0) (a := a) hcs hσ o h0 h2 (t := α - a) (by linarith [hα.1]) (by linarith [hα.2]) hr0
    rw [show a + (α - a) = α by ring] at hn
    have hn' : nsq (Lm c s σ (circ r α) + o - ((1 - lam) • (Lm c s σ (circ r0 a) + o) + lam • (Lm c s σ (circ r0 (a + Δ)) + o))) ≤ ρ ^ 2 :=
      hn.trans (by gcongr)
    obtain ⟨b1, b2⟩ := box_of_near hn' hρ0
    rw [← hsym (circ r α)]
    apply hbox
    · have e : (Lm c s σ (circ r α) + o).1 - c1 = ((1 - lam) * ((Lm c s σ (circ r0 a) + o).1 - c1) + lam * ((Lm c s σ (circ r0 (a + Δ)) + o).1 - c1))
          + ((Lm c s σ (circ r α) + o).1 - ((1 - lam) • (Lm c s σ (circ r0 a) + o) + lam • (Lm c s σ (circ r0 (a + Δ)) + o)).1) := by
        simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]; ring
      have hq : |(1 - lam) * ((Lm c s σ (circ r0 a) + o).1 - c1) + lam * ((Lm c s σ (circ r0 (a + Δ)) + o).1 - c1)| ≤ Hp - ρ := by
        calc _ ≤ |(1 - lam) * ((Lm c s σ (circ r0 a) + o).1 - c1)| + |lam * ((Lm c s σ (circ r0 (a + Δ)) + o).1 - c1)| := abs_add_le _ _
          _ = (1 - lam) * |(Lm c s σ (circ r0 a) + o).1 - c1| + lam * |(Lm c s σ (circ r0 (a + Δ)) + o).1 - c1| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - lam), abs_of_nonneg hl0]
          _ ≤ (1 - lam) * (Hp - ρ) + lam * (Hp - ρ) := by gcongr <;> linarith
          _ = Hp - ρ := by ring
      rw [e]
      calc _ ≤ _ := abs_add_le _ _
        _ ≤ (Hp - ρ) + ρ := add_le_add hq (by simpa only [Prod.fst_sub] using b1)
        _ = Hp := by ring
    · have e : (Lm c s σ (circ r α) + o).2 - c2 = ((1 - lam) * ((Lm c s σ (circ r0 a) + o).2 - c2) + lam * ((Lm c s σ (circ r0 (a + Δ)) + o).2 - c2))
          + ((Lm c s σ (circ r α) + o).2 - ((1 - lam) • (Lm c s σ (circ r0 a) + o) + lam • (Lm c s σ (circ r0 (a + Δ)) + o)).2) := by
        simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]; ring
      have hq : |(1 - lam) * ((Lm c s σ (circ r0 a) + o).2 - c2) + lam * ((Lm c s σ (circ r0 (a + Δ)) + o).2 - c2)| ≤ Hq - ρ / √3 := by
        calc _ ≤ |(1 - lam) * ((Lm c s σ (circ r0 a) + o).2 - c2)| + |lam * ((Lm c s σ (circ r0 (a + Δ)) + o).2 - c2)| := abs_add_le _ _
          _ = (1 - lam) * |(Lm c s σ (circ r0 a) + o).2 - c2| + lam * |(Lm c s σ (circ r0 (a + Δ)) + o).2 - c2| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - lam), abs_of_nonneg hl0]
          _ ≤ (1 - lam) * (Hq - ρ / √3) + lam * (Hq - ρ / √3) := by gcongr <;> linarith
          _ = Hq - ρ / √3 := by ring
      rw [e]
      calc _ ≤ _ := abs_add_le _ _
        _ ≤ (Hq - ρ / √3) + ρ / √3 := add_le_add hq (by simpa only [Prod.snd_sub] using b2)
        _ = Hq := by ring)
  rw [hI] at this
  simpa using this

end SigmaFourteen.PartH
