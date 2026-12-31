import Solutions.Sigma15.NumGeo1
/-!
# The function `G` near a table angle: Taylor polynomial, errors of the tables and of the point
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open SigmaFourteen Arcs

/-- `GG` in Cartesian coordinates, for the direction `(c, s)` -/
def gg (r c s l₁ l₂ y₁ y₂ : ℝ) : ℝ := r ^ 2 + l₁ ^ 2 + l₂ ^ 2 - 2 * (l₁ * y₁ + l₂ * y₂) + 2 * r * (c * (l₁ - y₁) + s * (l₂ - y₂))
theorem GG_eq (r α : ℝ) (l y : PQ) : GG r α l y = gg r (Real.cos α) (Real.sin α) l.1 (√3 * l.2) y.1 (√3 * y.2) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : √3 ≠ 0 := by positivity
  have e : (r * Real.sin α / √3) = √3 * (r * Real.sin α) / 3 := by field_simp; rw [h3]
  simp only [GG, gg, nsq, circ, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  rw [e]
  linear_combination (r ^ 2) * Real.cos_sq_add_sin_sq α + (r ^ 2 * Real.sin α ^ 2 / 3 - l.2 ^ 2 + 2 * l.2 * y.2) * h3
theorem VV_eq (α : ℝ) (l y : PQ) : VV α l y = Real.cos α * (√3 * l.2 - √3 * y.2) - Real.sin α * (l.1 - y.1) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : √3 ≠ 0 := by positivity
  simp only [VV, circ, Prod.fst_sub, Prod.snd_sub]
  field_simp

theorem gg_deriv (r l₁ l₂ y₁ y₂ α : ℝ) : HasDerivAt (fun α => gg r (Real.cos α) (Real.sin α) l₁ l₂ y₁ y₂) (2 * r * (Real.cos α * (l₂ - y₂) - Real.sin α * (l₁ - y₁))) α := by
  have := (((Real.hasDerivAt_cos α).mul_const (l₁ - y₁)).add ((Real.hasDerivAt_sin α).mul_const (l₂ - y₂))).const_mul (2 * r)
  have := this.const_add (r ^ 2 + l₁ ^ 2 + l₂ ^ 2 - 2 * (l₁ * y₁ + l₂ * y₂))
  refine this.congr_deriv ?_
  ring

/-- Cauchy's inequality -/
theorem cs2 {a b c d M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) (h : a ^ 2 + b ^ 2 ≤ M ^ 2) (h' : c ^ 2 + d ^ 2 ≤ N ^ 2) : |a * c + b * d| ≤ M * N := by
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  calc (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by nlinarith [sq_nonneg (a * d - b * c)]
    _ ≤ M ^ 2 * N ^ 2 := by gcongr
    _ = _ := by ring
theorem add_le_sqrt2 {a b M : ℝ} (hM : 0 ≤ M) (h : a ^ 2 + b ^ 2 ≤ M ^ 2) : |a| + |b| ≤ 1.4143 * M := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have := sq_abs a; have := sq_abs b
  nlinarith [sq_nonneg (|a| - |b|), sq_nonneg M]

theorem sin_dev (θ : ℝ) : |Real.sin θ - θ| ≤ |θ| ^ 3 / 6 := by
  have key : ∀ x : ℝ, 0 ≤ x → |Real.sin x - x| ≤ x ^ 3 / 6 := fun x hx => by
    have h1 := Real.sin_ge_sub_cube hx; have h2 := Real.sin_le hx
    rw [abs_le]; constructor <;> linarith [pow_nonneg hx 3]
  rcases le_total 0 θ with h | h
  · rw [abs_of_nonneg h]; exact key θ h
  · have := key (-θ) (by linarith)
    rw [abs_of_nonpos h, ← abs_neg]; rwa [Real.sin_neg, show -Real.sin θ - -θ = -(Real.sin θ - θ) by ring] at this
theorem cos_dev (θ : ℝ) : |Real.cos θ - (1 - θ ^ 2 / 2)| ≤ |θ| ^ 4 / 24 := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := θ)
  have h2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have := Real.cos_sq' (θ / 2); have := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at this; linarith
  have h3 := sin_dev (θ / 2)
  have e4 : |θ| ^ 4 = θ ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pow_mul, sq_abs]
  rw [abs_of_nonneg (by linarith), h2, e4]
  -- `sin² ≥ (θ/2)² - 2 |θ/2| |sin - θ/2|`
  have h4 : |θ / 2| = |θ| / 2 := by rw [abs_div, abs_two]
  rw [h4] at h3
  have h5 : |(θ / 2) * (Real.sin (θ / 2) - θ / 2)| ≤ |θ| / 2 * ((|θ| / 2) ^ 3 / 6) := by
    rw [abs_mul, h4]; gcongr
  have h6 := (abs_le.1 h5).1
  have h7 : |θ| / 2 * ((|θ| / 2) ^ 3 / 6) = θ ^ 4 / 96 := by rw [← e4]; ring
  rw [h7] at h6
  nlinarith [sq_nonneg (Real.sin (θ / 2) - θ / 2)]

section
variable {a A B M t : ℝ}
/-- the Taylor polynomial of a sinusoid -/
theorem taylor (hM : 0 ≤ M) (h : A ^ 2 + B ^ 2 ≤ M ^ 2) {θ : ℝ} (ht : |θ| ≤ t) (ht2 : t ≤ 2) :
    |(Real.cos (a + θ) * A + Real.sin (a + θ) * B) - ((Real.cos a * A + Real.sin a * B) + θ * (Real.cos a * B - Real.sin a * A) - θ ^ 2 / 2 * (Real.cos a * A + Real.sin a * B))| ≤
      M * t ^ 3 / 4 := by
  have hU : |Real.cos a * A + Real.sin a * B| ≤ 1 * M := cs2 (by norm_num) hM (by rw [Real.cos_sq_add_sin_sq]; norm_num) h
  have hV : |Real.cos a * B + Real.sin a * -A| ≤ 1 * M := cs2 (by norm_num) hM (by rw [Real.cos_sq_add_sin_sq]; norm_num) (by linarith [neg_sq A])
  have e : (Real.cos (a + θ) * A + Real.sin (a + θ) * B) - ((Real.cos a * A + Real.sin a * B) + θ * (Real.cos a * B - Real.sin a * A) - θ ^ 2 / 2 * (Real.cos a * A + Real.sin a * B)) =
      (Real.cos θ - (1 - θ ^ 2 / 2)) * (Real.cos a * A + Real.sin a * B) + (Real.sin θ - θ) * (Real.cos a * B + Real.sin a * -A) := by
    rw [Real.cos_add, Real.sin_add]; ring
  rw [e]
  have h0 := abs_nonneg θ
  have ht0 := h0.trans ht
  calc _ ≤ |θ| ^ 4 / 24 * (1 * M) + |θ| ^ 3 / 6 * (1 * M) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
        · exact mul_le_mul (cos_dev θ) hU (abs_nonneg _) (by positivity)
        · exact mul_le_mul (sin_dev θ) hV (abs_nonneg _) (by positivity)
    _ = M * |θ| ^ 3 * (|θ| / 24 + 1 / 6) := by ring
    _ ≤ M * t ^ 3 * (1 / 4) := by gcongr; linarith
    _ = _ := by ring

variable {c s c' s' B' u J : ℝ} (hM : 0 ≤ M) (hu : 0 ≤ u) (h : A ^ 2 + B ^ 2 ≤ M ^ 2) (hc : |c' - c| ≤ u) (hs : |s' - s| ≤ u) (hc1 : |c'| ≤ 1) (hs1 : |s'| ≤ 1) (hB : |B' - B| ≤ J * u)
include hM hu h hc hs hB
include hs1 in
/-- errors of the tables -/
theorem tabU : |(c' * A + s' * B') - (c * A + s * B)| ≤ u * (1.4143 * M + J) := by
  have e : (c' * A + s' * B') - (c * A + s * B) = (c' - c) * A + (s' - s) * B + s' * (B' - B) := by ring
  rw [e]
  have := add_le_sqrt2 hM h
  calc _ ≤ u * |A| + u * |B| + 1 * (J * u) := by
        refine (abs_add_three _ _ _).trans ?_
        simp only [abs_mul]; gcongr
    _ = u * (|A| + |B|) + J * u := by ring
    _ ≤ u * (1.4143 * M) + J * u := by gcongr
    _ = _ := by ring
include hc1 in
theorem geo_tabV : |(c' * B' - s' * A) - (c * B - s * A)| ≤ u * (1.4143 * M + J) := by
  have e : (c' * B' - s' * A) - (c * B - s * A) = (c' - c) * B + -(s' - s) * A + c' * (B' - B) := by ring
  rw [e]
  have := add_le_sqrt2 hM h
  calc _ ≤ u * |B| + u * |A| + 1 * (J * u) := by
        refine (abs_add_three _ _ _).trans ?_
        simp only [abs_mul, abs_neg]; gcongr
    _ = u * (|A| + |B|) + J * u := by ring
    _ ≤ u * (1.4143 * M) + J * u := by gcongr
    _ = _ := by ring
end

/-- **`G` against its Taylor polynomial with the entries of the tables** -/
theorem gg_taylor {r a l₁ l₂ l₂' Y₁ Y₂ M m t u J c' s' θ : ℝ} (hr : 0 ≤ r) (hM : 0 ≤ M) (hu : 0 ≤ u) (h : (l₁ - Y₁) ^ 2 + (l₂ - Y₂) ^ 2 ≤ M ^ 2)
    (hc : |c' - Real.cos a| ≤ u) (hs : |s' - Real.sin a| ≤ u) (hc1 : |c'| ≤ 1) (hs1 : |s'| ≤ 1) (hl : |l₂' - l₂| ≤ J * u) (hY : |Y₂| ≤ 1.22)
    (hm : 1.4143 * M + J ≤ m) (ht : |θ| ≤ t) (ht2 : t ≤ 2) :
    |gg r (Real.cos (a + θ)) (Real.sin (a + θ)) l₁ l₂ Y₁ Y₂ - (r ^ 2 + l₁ ^ 2 + l₂ ^ 2 - 2 * (l₁ * Y₁ + l₂' * Y₂) +
      2 * r * ((c' * (l₁ - Y₁) + s' * (l₂' - Y₂)) + θ * (c' * (l₂' - Y₂) - s' * (l₁ - Y₁)) - θ ^ 2 / 2 * (c' * (l₁ - Y₁) + s' * (l₂' - Y₂))))| ≤
      2.44 * (J * u) + 2 * r * (u * m) * (1 + t + t ^ 2 / 2) + r * M * t ^ 3 / 2 := by
  have hB : |(l₂' - Y₂) - (l₂ - Y₂)| ≤ J * u := by rwa [sub_sub_sub_cancel_right]
  have hU := (tabU hM hu h hc hs hs1 hB).trans (mul_le_mul_of_nonneg_left hm hu)
  have hV := (geo_tabV hM hu h hc hs hc1 hB).trans (mul_le_mul_of_nonneg_left hm hu)
  have hT := taylor (a := a) hM h ht ht2
  set U := Real.cos a * (l₁ - Y₁) + Real.sin a * (l₂ - Y₂)
  set V := Real.cos a * (l₂ - Y₂) - Real.sin a * (l₁ - Y₁)
  set U' := c' * (l₁ - Y₁) + s' * (l₂' - Y₂)
  set V' := c' * (l₂' - Y₂) - s' * (l₁ - Y₁)
  set Z := Real.cos (a + θ) * (l₁ - Y₁) + Real.sin (a + θ) * (l₂ - Y₂)
  have h0 := abs_nonneg θ
  have ht0 := h0.trans ht
  have um : 0 ≤ u * m := (abs_nonneg _).trans hU
  have hθ2 : |θ ^ 2 / 2| ≤ t ^ 2 / 2 := by rw [abs_div, abs_two, abs_pow]; gcongr
  have e : gg r (Real.cos (a + θ)) (Real.sin (a + θ)) l₁ l₂ Y₁ Y₂ - (r ^ 2 + l₁ ^ 2 + l₂ ^ 2 - 2 * (l₁ * Y₁ + l₂' * Y₂) + 2 * r * (U' + θ * V' - θ ^ 2 / 2 * U')) =
      2 * Y₂ * (l₂' - l₂) + 2 * r * ((Z - (U + θ * V - θ ^ 2 / 2 * U)) + (-(U' - U) + -θ * (V' - V) + θ ^ 2 / 2 * (U' - U))) := by
    simp only [gg]; ring
  rw [e]
  have h1 : |2 * Y₂ * (l₂' - l₂)| ≤ 2.44 * (J * u) := by
    rw [abs_mul, abs_mul, abs_two]; exact mul_le_mul (by linarith) hl (abs_nonneg _) (by norm_num)
  have h2 : |-(U' - U) + -θ * (V' - V) + θ ^ 2 / 2 * (U' - U)| ≤ u * m + t * (u * m) + t ^ 2 / 2 * (u * m) := by
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_neg, abs_mul, abs_mul, abs_neg]; gcongr
  calc _ ≤ 2.44 * (J * u) + 2 * r * (M * t ^ 3 / 4 + (u * m + t * (u * m) + t ^ 2 / 2 * (u * m))) := by
        refine (abs_add_le _ _).trans (add_le_add h1 ?_)
        rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * r)]
        exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hT h2)) (by linarith)
    _ = _ := by ring

/-- **An error of the point**: `w = |X + l|`. -/
theorem gg_shift {r c s l₁ l₂ y₁ y₂ Y₁ Y₂ e : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (he : 0 ≤ e) (hd : (y₁ - Y₁) ^ 2 + (y₂ - Y₂) ^ 2 ≤ e ^ 2)
    (hY : Y₁ ^ 2 + Y₂ ^ 2 ≤ 1.22 ^ 2) (hy : y₁ ^ 2 + y₂ ^ 2 ≤ 1.22 ^ 2) :
    ∃ w, 0 ≤ w ∧ |gg r c s l₁ l₂ y₁ y₂ - gg r c s l₁ l₂ Y₁ Y₂| ≤ 2 * (e * w) ∧ w ^ 2 ≤ gg r c s l₁ l₂ Y₁ Y₂ + 2.44 * w ∧ w ^ 2 ≤ gg r c s l₁ l₂ y₁ y₂ + 2.44 * w ∧
      ∀ L, 0 ≤ r → 0 ≤ L → l₁ ^ 2 + l₂ ^ 2 ≤ L ^ 2 → w ≤ r + L := by
  set p := r * c + l₁
  set q := r * s + l₂
  have hw : √(p ^ 2 + q ^ 2) ^ 2 = p ^ 2 + q ^ 2 := Real.sq_sqrt (by positivity)
  have k : ∀ z₁ z₂, gg r c s l₁ l₂ z₁ z₂ = p ^ 2 + q ^ 2 - 2 * (z₁ * p + z₂ * q) := fun z₁ z₂ => by
    simp only [gg, p, q]; linear_combination (-r ^ 2) * hcs
  refine ⟨√(p ^ 2 + q ^ 2), Real.sqrt_nonneg _, ?_, ?_, ?_, fun L hr hL h => ?_⟩
  · have := cs2 he (Real.sqrt_nonneg _) hd hw.ge
    rw [k, k, show p ^ 2 + q ^ 2 - 2 * (y₁ * p + y₂ * q) - (p ^ 2 + q ^ 2 - 2 * (Y₁ * p + Y₂ * q)) = -(2 * ((y₁ - Y₁) * p + (y₂ - Y₂) * q)) by ring, abs_neg, abs_mul, abs_two]
    linarith
  · have := (abs_le.1 (cs2 (by norm_num) (Real.sqrt_nonneg _) hY hw.ge)).2
    rw [k, hw]; linarith
  · have := (abs_le.1 (cs2 (by norm_num) (Real.sqrt_nonneg _) hy hw.ge)).2
    rw [k, hw]; linarith
  · have := (abs_le.1 (cs2 (by norm_num) hL (hcs.trans (one_pow 2).symm).le h)).2
    have := mul_le_mul_of_nonneg_left this hr
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have e : p ^ 2 + q ^ 2 = r ^ 2 + 2 * (r * (c * l₁ + s * l₂)) + (l₁ ^ 2 + l₂ ^ 2) := by simp only [p, q]; linear_combination r ^ 2 * hcs
    rw [e]; linarith

/-- the budget: dropped terms, tables, cubic terms -/
theorem budget {r ρ rp Rp a₁ a₂ e t u k0 K Ub J : ℝ} (hr : 0 ≤ r) (hrp : r ≤ rp) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 2) (hρr : ρ ≤ rp) (hR : Rp = rp + 3.5) (he : 0 ≤ e) (he1 : e ≤ 1 / 16)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hu1 : u ≤ 1 / 1000) (hK : Rp ≤ K) (hk : 8 * K ^ 2 + 4 * K * (K + 2) + 16 ≤ k0) (hJ : J ≤ Rp) (hU : Ub ≤ Rp + e + u * (2 * Rp)) :
    r * (2 * t * a₂ + t ^ 2 * (a₁ + a₂)) + ρ * (2 * a₂ + 2 * t * (a₁ + a₂) + t ^ 2 * (a₁ + a₂ + Ub)) + (2.44 * (J * u) + 2 * r * (u * (2 * Rp)) * (1 + t + t ^ 2 / 2) + r * (Rp + e) * t ^ 3 / 2) ≤
      r * (2 * t * a₂ + t ^ 2 * (a₁ + a₂)) + ρ * (2 * a₂ + 2 * t * (a₁ + a₂) + t ^ 2 * (a₁ + a₂ + Rp)) + k0 * u + rp * Rp * t ^ 3 + e * ρ := by
  have hrp0 : 0 ≤ rp := hr.trans hrp
  have t3 : 0 ≤ t ^ 3 := by positivity
  have q1 : t ^ 2 ≤ 1 + t ^ 3 := by nlinarith [sq_nonneg (t - 1), mul_nonneg ht (sq_nonneg (t - 1))]
  have q2 : 1 + t + t ^ 2 / 2 ≤ 2 + t ^ 3 := by nlinarith [sq_nonneg (t - 1), mul_nonneg ht (sq_nonneg (t - 1)), mul_nonneg ht (sq_nonneg (t - 7 / 8))]
  have hRp : 0 ≤ Rp := by linarith
  have w0 : 0 ≤ e + u * (2 * Rp) := by positivity
  have s1 : ρ * (t ^ 2 * (Ub - Rp)) ≤ ρ * (e + u * (2 * Rp)) + rp * (e + u * (2 * Rp)) * t ^ 3 := by
    calc ρ * (t ^ 2 * (Ub - Rp)) ≤ ρ * ((1 + t ^ 3) * (e + u * (2 * Rp))) := by
          refine mul_le_mul_of_nonneg_left ?_ hρ
          exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans (mul_le_mul_of_nonneg_right q1 w0)
      _ = ρ * (e + u * (2 * Rp)) + ρ * (e + u * (2 * Rp)) * t ^ 3 := by ring
      _ ≤ _ := by gcongr
  have s2 : 2 * r * (u * (2 * Rp)) * (1 + t + t ^ 2 / 2) ≤ 2 * rp * (u * (2 * Rp)) * (2 + t ^ 3) := by gcongr
  have s3 : r * (Rp + e) * t ^ 3 / 2 ≤ rp * (Rp + e) * t ^ 3 / 2 := by gcongr
  have s4 : ρ * (e + u * (2 * Rp)) ≤ ρ * e + 1 / 2 * (u * (2 * Rp)) := by rw [mul_add]; gcongr
  have s5 : rp * t ^ 3 * (e + u * (2 * Rp) + 4 * u * Rp + (Rp + e) / 2) ≤ rp * t ^ 3 * Rp := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : u * Rp ≤ 1 / 1000 * Rp := by gcongr
    linarith
  have s6 : u * (Rp + 2.44 * J + 8 * rp * Rp) ≤ u * k0 := by
    refine mul_le_mul_of_nonneg_left ?_ hu
    nlinarith
  nlinarith
end SigmaFifteen.Num
