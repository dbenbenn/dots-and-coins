import Solutions.Sigma15R.PrA
import Solutions.Sigma14R.RH
/-! # Pairs: means of waves, and the reduction of the pair bounds to `H ≤ P` on torus × angle

A wave has a frequency `(a, b)` in PQ coordinates (`a ≡ b mod 2` for the lattice), a mode `m` and the direction `ch a b` of its frequency:
`cos (π (a x₁ + b x₂) + m (ψ - ch a b - π/2))`. Its mean over the common rotation is `J_m cos (m φ)` with no further phase. -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.FarR
open MeasureTheory SigmaFourteen Finset SigmaFifteen SigmaFifteen.One

/-- the direction of the frequency `(a, b)` -/
def ch (a b : ℤ) : ℝ := (⟨a, b / √3⟩ : ℂ).arg
/-- the phase of a wave -/
def phs (a b : ℤ) (m : ℕ) (x : PQ) (ψ : ℝ) : ℝ := Real.pi * (a * x.1 + b * x.2) + m * (ψ - ch a b - Real.pi / 2)
/-- the shell of a frequency: `12 |q|²` -/
def shN (a b : ℤ) : ℕ := (3 * a ^ 2 + b ^ 2).toNat

theorem shN_cast (a b : ℤ) : ((shN a b : ℕ) : ℝ) = 3 * a ^ 2 + b ^ 2 := by
  have : ((shN a b : ℕ) : ℤ) = 3 * a ^ 2 + b ^ 2 := Int.toNat_of_nonneg (by positivity)
  exact_mod_cast this

theorem phase_circ (a b : ℤ) (r θ : ℝ) : Real.pi * (a * (circ r θ).1 + b * (circ r θ).2) = wn (shN a b) * r * Real.cos (θ - ch a b) := by
  have h30 : √3 ≠ (0 : ℝ) := by positivity
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  set w : ℂ := ⟨a, b / √3⟩ with hw
  have hn : wn (shN a b) = Real.pi * ‖w‖ := by
    have : ‖w‖ = √(((shN a b : ℕ) : ℝ) / 12) * 2 := by
      rw [Complex.norm_def, Complex.normSq_apply, shN_cast, show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq (by norm_num)], ← Real.sqrt_mul (by positivity)]
      congr 1; simp only [hw]; field_simp; rw [h3]; ring
    unfold wn; rw [this]; ring
  have hc : ‖w‖ * Real.cos (ch a b) = a := Complex.norm_mul_cos_arg w
  have hs : ‖w‖ * Real.sin (ch a b) = b / √3 := Complex.norm_mul_sin_arg w
  rw [hn, Real.cos_sub]; simp only [circ]
  linear_combination (-Real.pi * r * Real.cos θ) * hc - Real.pi * r * Real.sin θ * hs

theorem hasAvg_shift {F : ℝ → ℝ} {m : ℝ} (hF : Function.Periodic F (2 * Real.pi)) (hc : Continuous F) (h : HasAvg F m) (β : ℝ) : HasAvg (fun α => F (α + β)) m :=
  ⟨(hc.comp (continuous_add_const β)).intervalIntegrable _ _, by rw [integral_period hF β, h.2]⟩

theorem hasAvg_BJ (m : ℕ) (x : ℝ) : HasAvg (fun τ => Real.cos (m * τ - x * Real.sin τ)) (BJ m x) :=
  ⟨(by fun_prop : Continuous _).intervalIntegrable _ _, by unfold BJ; field_simp⟩
theorem hasAvg_BJs (m : ℕ) (x : ℝ) : HasAvg (fun τ => Real.sin (m * τ - x * Real.sin τ)) 0 := by
  refine ⟨(by fun_prop : Continuous _).intervalIntegrable _ _, ?_⟩
  have hp : Function.Periodic (fun τ => Real.sin (m * τ - x * Real.sin τ)) (2 * Real.pi) := fun τ => by
    dsimp only; rw [Real.sin_add_two_pi, show m * (τ + 2 * Real.pi) - x * Real.sin τ = m * τ - x * Real.sin τ + m * (2 * Real.pi) by ring, Real.sin_add_nat_mul_two_pi]
  have h := integral_period_neg hp
  have e : ∀ τ : ℝ, Real.sin (m * -τ - x * Real.sin (-τ)) = -Real.sin (m * τ - x * Real.sin τ) := fun τ => by rw [show m * -τ - x * Real.sin (-τ) = -(m * τ - x * Real.sin τ) by rw [Real.sin_neg]; ring, Real.sin_neg]
  simp only [e, intervalIntegral.integral_neg] at h
  rw [mul_zero]; linarith

theorem phs_circ (a b : ℤ) (m : ℕ) (r φ α : ℝ) :
    phs a b m (circ r (α + φ)) α = (m * (α + (φ - ch a b - Real.pi / 2)) - wn (shN a b) * r * Real.sin (α + (φ - ch a b - Real.pi / 2))) - m * φ := by
  unfold phs; rw [phase_circ, show α + φ - ch a b = (α + (φ - ch a b - Real.pi / 2)) + Real.pi / 2 by ring, Real.cos_add_pi_div_two]; ring

/-- **mean of a cosine wave** -/
theorem hasAvg_cos (a b : ℤ) (m : ℕ) (r φ : ℝ) :
    HasAvg (fun α => Real.cos (phs a b m (circ r (α + φ)) α)) (BJ m (wn (shN a b) * r) * Real.cos (m * φ)) := by
  have h := ((hasAvg_BJ m (wn (shN a b) * r)).mul (Real.cos (m * φ))).add ((hasAvg_BJs m (wn (shN a b) * r)).mul (Real.sin (m * φ)))
  have h2 := hasAvg_shift (fun τ => by
    rw [Real.sin_add_two_pi, show m * (τ + 2 * Real.pi) - wn (shN a b) * r * Real.sin τ = m * τ - wn (shN a b) * r * Real.sin τ + m * (2 * Real.pi) by ring, Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi])
    (by fun_prop) h (φ - ch a b - Real.pi / 2)
  convert h2 using 1
  · ext α; rw [phs_circ, Real.cos_sub]; ring
  · ring
/-- **mean of a sine wave** -/
theorem hasAvg_sin (a b : ℤ) (m : ℕ) (r φ : ℝ) :
    HasAvg (fun α => Real.sin (phs a b m (circ r (α + φ)) α)) (-(BJ m (wn (shN a b) * r) * Real.sin (m * φ))) := by
  have h := ((hasAvg_BJs m (wn (shN a b) * r)).mul (Real.cos (m * φ))).add ((hasAvg_BJ m (wn (shN a b) * r)).mul (-Real.sin (m * φ)))
  have h2 := hasAvg_shift (fun τ => by
    rw [Real.sin_add_two_pi, show m * (τ + 2 * Real.pi) - wn (shN a b) * r * Real.sin τ = m * τ - wn (shN a b) * r * Real.sin τ + m * (2 * Real.pi) by ring, Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi])
    (by fun_prop) h (φ - ch a b - Real.pi / 2)
  convert h2 using 1
  · ext α; rw [phs_circ, Real.sin_sub]; ring
  · ring

/-- a wave term: frequency, mode, coefficients of cosine and sine -/
structure Wave where
  a : ℤ
  b : ℤ
  m : ℕ
  c : ℝ
  d : ℝ
/-- a trigonometric polynomial on torus × angle -/
def TP (p0 : ℝ) (l : List Wave) (x : PQ) (ψ : ℝ) : ℝ := p0 + (l.map fun t => t.c * Real.cos (phs t.a t.b t.m x ψ) + t.d * Real.sin (phs t.a t.b t.m x ψ)).sum
/-- the terms of its mean -/
def tser (l : List Wave) : List (ℕ × ℕ × ℝ) := l.map fun t => (shN t.a t.b, t.m, t.c)

theorem hasAvg_TP (p0 : ℝ) (l : List Wave) (r φ : ℝ) : HasAvg (fun α => TP p0 l (circ r (α + φ)) α)
    (ser2 p0 (tser l) r φ - (l.map fun t => t.d * (BJ t.m (wn (shN t.a t.b) * r) * Real.sin (t.m * φ))).sum) := by
  induction l with
  | nil => simpa [TP, ser2, tser] using HasAvg.const p0
  | cons t l ih =>
    have h := (((hasAvg_cos t.a t.b t.m r φ).mul t.c).add ((hasAvg_sin t.a t.b t.m r φ).mul t.d)).add ih
    convert h using 1
    · ext α; simp only [TP, List.map_cons, List.sum_cons]; ring
    · simp only [ser2, tser, List.map_cons, List.sum_cons]; ring

theorem sum_odd (l : List Wave) (r φ : ℝ) : (l.map fun t => t.d * (BJ t.m (wn (shN t.a t.b) * r) * Real.sin (t.m * -φ))).sum = -(l.map fun t => t.d * (BJ t.m (wn (shN t.a t.b) * r) * Real.sin (t.m * φ))).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons]; rw [ih, mul_neg, Real.sin_neg]; ring

theorem avg_mono_ae {F G : ℝ → ℝ} {m m' : ℝ} (h : HasAvg F m) (h' : HasAvg G m') (hc : ∀ᵐ α ∂volume.restrict (Set.Ioc 0 (2 * Real.pi)), F α ≤ G α) : m ≤ m' := by
  have pi := Real.pi_pos
  have := intervalIntegral.integral_mono_ae_restrict (by positivity : (0 : ℝ) ≤ 2 * Real.pi) h.1 h'.1 (by
    rw [Filter.EventuallyLE, ← restrict_Ioc_eq_restrict_Icc]; exact hc)
  rw [h.2, h'.2] at this
  exact le_of_mul_le_mul_left this (by positivity)

open SigmaFourteen.Rotlat in
theorem ae_shift {r : ℝ} (hr : 0 < r) (β : ℝ) : ∀ᵐ α ∂volume.restrict (Set.Ioc 0 (2 * Real.pi)), ¬ isLat (circ r (α + β)) := by
  have c : (Set.Ioc 0 (2 * Real.pi) ∩ {α | isLat (circ r (α + β))}).Countable := by
    refine Set.MapsTo.countable_of_injOn (f := fun α => circ r α) (t := Set.range fun p : ℤ × ℤ => rot (-β) (latPt p.1 p.2)) (fun α hα => ?_) ((circ_inj hr).mono Set.inter_subset_left) (Set.countable_range _)
    obtain ⟨i, j, h⟩ := hα.2
    refine ⟨(i, j), ?_⟩
    dsimp only; rw [← h, rot_circ]; congr 1; ring
  rw [ae_restrict_iff' measurableSet_Ioc]
  exact (c.ae_notMem volume).mono fun α hα hl h => hα ⟨hl, h⟩

open SigmaFourteen.Rotlat in
/-- **Reduction of the bound of the three corners** to an inequality on torus × angle away from the lattice points -/
theorem two_of_le {z p0 : ℝ} {l : List Wave} (hz : 0 < z)
    (H : ∀ (x : PQ) (ψ : ℝ), ¬ isLat x → ¬ isLat (circ z ψ) → ¬ isLat (x - circ z ψ) → Hs x (circ z ψ) ≤ TP p0 l x ψ)
    {r φ : ℝ} (hr : 0 < r) (h' : 0 < opp r z φ) :
    v3 r z φ + v3 (opp r z φ) z (ang (opp r z φ) z r) + v3 r (opp r z φ) (ang r (opp r z φ) z) ≤ ser2 p0 (tser l) r φ := by
  have key : ∀ φ, 0 < opp r z φ → v3 r z φ + v3 (opp r z φ) z (ang (opp r z φ) z r) + v3 r (opp r z φ) (ang r (opp r z φ) z) ≤
      ser2 p0 (tser l) r φ - (l.map fun t => t.d * (BJ t.m (wn (shN t.a t.b) * r) * Real.sin (t.m * φ))).sum := fun φ h' => by
    refine avg_mono_ae (hasAvg_Hs hr hz h') (hasAvg_TP p0 l r φ) ?_
    obtain ⟨β, hβ, -, -⟩ := exists_diff r z φ
    filter_upwards [ae_shift hr φ, ae_shift hz 0, ae_shift h' β] with α h1 h2 h3
    rw [add_zero] at h2; rw [← hβ] at h3
    exact H _ _ h1 h2 h3
  have e : opp r z (-φ) = opp r z φ := by unfold opp; rw [Real.cos_neg]
  have a := key φ h'
  have b := key (-φ) (by rw [e]; exact h')
  rw [e, v3_congr (Real.cos_neg φ)] at b
  have s1 : ser2 p0 (tser l) r (-φ) = ser2 p0 (tser l) r φ := by
    unfold ser2; simp only [mul_neg, Real.cos_neg]
  have s2 : (l.map fun t => t.d * (BJ t.m (wn (shN t.a t.b) * r) * Real.sin (t.m * -φ))).sum = -(l.map fun t => t.d * (BJ t.m (wn (shN t.a t.b) * r) * Real.sin (t.m * φ))).sum := by
    exact sum_odd l r φ
  rw [s1, s2] at b
  linarith

open SigmaFourteen.Rotlat in
/-- **Reduction of the bound of one corner** -/
theorem one_of_le {z p0 : ℝ} {l : List Wave} (hz : 0 < z)
    (H : ∀ (x : PQ) (ψ : ℝ), ¬ isLat x → ¬ isLat (circ z ψ) → Fp x (circ z ψ) ≤ TP p0 l x ψ)
    {r φ : ℝ} (hr : 0 < r) : v3 r z φ ≤ ser2 p0 (tser l) r φ := by
  have key : ∀ φ, v3 r z φ ≤ ser2 p0 (tser l) r φ - (l.map fun t => t.d * (BJ t.m (wn (shN t.a t.b) * r) * Real.sin (t.m * φ))).sum := fun φ => by
    refine avg_mono_ae (hasAvg_Fs r z φ) (hasAvg_TP p0 l r φ) ?_
    filter_upwards [ae_shift hr φ, ae_shift hz 0] with α h1 h2
    rw [add_zero] at h2
    exact H _ _ h1 h2
  have a := key φ
  have b := key (-φ)
  rw [v3_congr (Real.cos_neg φ)] at b
  have s1 : ser2 p0 (tser l) r (-φ) = ser2 p0 (tser l) r φ := by
    unfold ser2; simp only [mul_neg, Real.cos_neg]
  have s2 : (l.map fun t => t.d * (BJ t.m (wn (shN t.a t.b) * r) * Real.sin (t.m * -φ))).sum = -(l.map fun t => t.d * (BJ t.m (wn (shN t.a t.b) * r) * Real.sin (t.m * φ))).sum := by
    exact sum_odd l r φ
  rw [s1, s2] at b
  linarith
end SigmaFifteen.FarR
#print axioms SigmaFifteen.FarR.two_of_le
#print axioms SigmaFifteen.FarR.one_of_le
