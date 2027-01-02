import Solutions.Sigma15R.TriV
/-! # Pairs: the left sides as means over the angle

`Fp x y` is the pair term of two partners in one position (unit of `v3`). `Hs x w` = the three corners of the triangle `0, x, w`. -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.FarR
open MeasureTheory SigmaFourteen Finset SigmaFifteen SigmaFifteen.One

/-- the pair term of the partners `x`, `y` in one position -/
def Fp (x y : PQ) : ℝ := -(κ * ∑ l ∈ range 3, ∑ i, ∑ j, ((q15 l).K i j : ℝ) * Pr (fDN i) (fDN j) (Band b15 l) x y)
/-- the three corners of the triangle `0, x, w` -/
def Hs (x w : PQ) : ℝ := Fp x w + Fp (x - w) (-w) + Fp x (x - w)

theorem hasAvg_Fp (r s a b : ℝ) : HasAvg (fun α => Fp (circ r (α + a)) (circ s (α + b))) (v3 r s (b - a)) := by
  have h := (HasAvg.sum (range 3) fun l _ => HasAvg.sum univ fun i _ => HasAvg.sum univ fun j _ =>
    (hasAvg_Pr (good_fDN i) (good_fDN j) (Band_subset b15 l) r s a b).mul ((q15 l).K i j : ℝ)).mul (-κ)
  convert h using 1
  · ext α; unfold Fp; ring
  · unfold v3 Vterm; ring

theorem v3_congr {r s θ θ' : ℝ} (h : Real.cos θ = Real.cos θ') : v3 r s θ = v3 r s θ' := by
  unfold v3; rw [Vterm_arccos, h, ← Vterm_arccos]

theorem circ_pi (r α : ℝ) : circ r (α + Real.pi) = -circ r α := by
  ext <;> simp [circ, Real.cos_add_pi, Real.sin_add_pi, neg_div]

theorem opp_sq (r s θ : ℝ) : opp r s θ ^ 2 = r ^ 2 + s ^ 2 - 2 * r * s * Real.cos θ := by
  unfold opp; refine Real.sq_sqrt ?_
  nlinarith [sq_nonneg (r - s * Real.cos θ), sq_nonneg (s * Real.sin θ), Real.sin_sq_add_cos_sq θ]

/-- the difference of two vectors that turn together turns with them -/
theorem exists_diff (r z φ : ℝ) : ∃ β, (∀ α, circ r (α + φ) - circ z α = circ (opp r z φ) (α + β)) ∧
    opp r z φ * Real.cos β = r * Real.cos φ - z ∧ opp r z φ * Real.sin β = r * Real.sin φ := by
  have h30 : √3 ≠ (0 : ℝ) := by positivity
  let y : ℂ := ⟨r * Real.cos φ - z, r * Real.sin φ⟩
  have hy : ‖y‖ = opp r z φ := by
    rw [Complex.norm_def, Complex.normSq_apply]; unfold opp; congr 1; simp only [y]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq φ
  have hc : opp r z φ * Real.cos y.arg = r * Real.cos φ - z := by rw [← hy]; exact Complex.norm_mul_cos_arg y
  have hs : opp r z φ * Real.sin y.arg = r * Real.sin φ := by rw [← hy]; exact Complex.norm_mul_sin_arg y
  refine ⟨y.arg, fun α => ?_, hc, hs⟩
  ext
  · simp only [circ, Prod.fst_sub, Real.cos_add]; linear_combination (-Real.cos α) * hc + Real.sin α * hs
  · simp only [circ, Prod.snd_sub, Real.sin_add]; field_simp; linear_combination (-Real.sin α) * hc - Real.cos α * hs

/-- **The left side of the pair bounds as a mean**: `x` at the angle `α + φ`, `w` at the angle `α`. -/
theorem hasAvg_Hs {r z φ : ℝ} (hr : 0 < r) (hz : 0 < z) (h' : 0 < opp r z φ) :
    HasAvg (fun α => Hs (circ r (α + φ)) (circ z α))
      (v3 r z φ + v3 (opp r z φ) z (ang (opp r z φ) z r) + v3 r (opp r z φ) (ang r (opp r z φ) z)) := by
  obtain ⟨β, hβ, hc, hs⟩ := exists_diff r z φ
  have sq := opp_sq r z φ
  set r' := opp r z φ
  have cosl_mem : ∀ {x y w θ : ℝ}, 0 < x → 0 < y → x ^ 2 + y ^ 2 - 2 * x * y * Real.cos θ = w ^ 2 → Real.cos (ang x y w) = Real.cos θ := fun {x y w θ} hx hy h => by
    have e : PartB.cosl x y w = Real.cos θ := by unfold PartB.cosl; rw [div_eq_iff (by positivity)]; linarith
    unfold ang; rw [e, Real.cos_arccos (Real.neg_one_le_cos θ) (Real.cos_le_one θ)]
  have e1 : v3 r z φ = v3 r z (0 - φ) := v3_congr (by rw [zero_sub, Real.cos_neg])
  have e2 : v3 r' z (ang r' z r) = v3 r' z (Real.pi - β) := v3_congr <| by
    refine cosl_mem h' hz ?_
    rw [Real.cos_pi_sub]; linear_combination sq + 2 * z * hc
  have e3 : v3 r r' (ang r r' z) = v3 r r' (β - φ) := v3_congr <| by
    refine cosl_mem hr h' ?_
    rw [Real.cos_sub]
    linear_combination sq - 2 * r * Real.cos φ * hc - 2 * r * Real.sin φ * hs - 2 * r ^ 2 * Real.sin_sq_add_cos_sq φ
  rw [e1, e2, e3]
  have h := ((hasAvg_Fp r z φ 0).add (hasAvg_Fp r' z β Real.pi)).add (hasAvg_Fp r r' φ β)
  convert h using 1
  ext α; unfold Hs; rw [hβ, circ_pi, add_zero]

theorem hasAvg_Fs (r z φ : ℝ) : HasAvg (fun α => Fp (circ r (α + φ)) (circ z α)) (v3 r z φ) := by
  have h := hasAvg_Fp r z φ 0
  rw [v3_congr (show Real.cos (0 - φ) = Real.cos φ by rw [zero_sub, Real.cos_neg])] at h
  simpa only [add_zero] using h
end SigmaFifteen.FarR
#print axioms SigmaFifteen.FarR.hasAvg_Hs
