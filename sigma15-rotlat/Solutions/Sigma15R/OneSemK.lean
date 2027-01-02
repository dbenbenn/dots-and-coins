import Solutions.Sigma15R.OneSemJ
/-! # One far partner: semantics of the program, part K (the test `edgeOK` of the edge of `M`)

For the points `C + H ξ` (`|ξᵢ| ≤ 1`) and the place `μ` (units `2^-20` of the interval):
`D(ξ, μ) = (r 2^20 + μ dr) |C + H ξ|² - 2^27 ((V₁ 2^20 + μ W₁)(C₁ + H₁ ξ₁) + (V₂ 2^20 + μ W₂)(C₂ + H₂ ξ₂))` is negative
on the side `μ < U + G ξ` (`up`) or `μ > U + G ξ` (not `up`). -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.FarR.OneB

def Dξ (C1 C2 H1 H2 V1 V2 W1 W2 r dr : ℤ) (ξ1 ξ2 μ : ℝ) : ℝ :=
  ((r : ℝ) * 1048576 + μ * dr) * ((C1 + H1 * ξ1) ^ 2 + 3 * (C2 + H2 * ξ2) ^ 2) -
    134217728 * (((V1 : ℝ) * 1048576 + μ * W1) * (C1 + H1 * ξ1) + ((V2 : ℝ) * 1048576 + μ * W2) * (C2 + H2 * ξ2))

theorem mul_le_abs {a ξ : ℝ} (h : |ξ| ≤ 1) : a * ξ ≤ |a| := by
  have := abs_mul a ξ
  calc a * ξ ≤ |a * ξ| := le_abs_self _
    _ = |a| * |ξ| := this
    _ ≤ |a| * 1 := mul_le_mul_of_nonneg_left h (abs_nonneg a)
    _ = |a| := mul_one _

theorem edgeOK_kill {C1 C2 H1 H2 V1 V2 W1 W2 r dr U G1 G2 : ℤ} {up : Bool} (h : edgeOK C1 C2 H1 H2 V1 V2 W1 W2 r dr U G1 G2 up = true)
    {ξ1 ξ2 μ : ℝ} (h1 : |ξ1| ≤ 1) (h2 : |ξ2| ≤ 1)
    (hμ : if up then μ < U + G1 * ξ1 + G2 * ξ2 else U + G1 * ξ1 + G2 * ξ2 < μ) : Dξ C1 C2 H1 H2 V1 V2 W1 W2 r dr ξ1 ξ2 μ < 0 := by
  unfold edgeOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hH1, hH2⟩, hdr⟩, hA⟩, hF⟩, hS⟩ := h
  obtain ⟨A, eA⟩ : ∃ A : ℝ, A = (r : ℝ) * 1048576 + U * dr := ⟨_, rfl⟩
  obtain ⟨N, eN⟩ : ∃ N : ℝ, N = (C1 : ℝ) * C1 + 3 * ((C2 : ℝ) * C2) := ⟨_, rfl⟩
  obtain ⟨B1, eB1⟩ : ∃ B : ℝ, B = (V1 : ℝ) * 1048576 + U * W1 := ⟨_, rfl⟩
  obtain ⟨B2, eB2⟩ : ∃ B : ℝ, B = (V2 : ℝ) * 1048576 + U * W2 := ⟨_, rfl⟩
  obtain ⟨WC, eWC⟩ : ∃ B : ℝ, B = (W1 : ℝ) * C1 + W2 * C2 := ⟨_, rfl⟩
  obtain ⟨q, eq⟩ : ∃ B : ℝ, B = (H1 : ℝ) * H1 + 3 * ((H2 : ℝ) * H2) := ⟨_, rfl⟩
  obtain ⟨l, el⟩ : ∃ B : ℝ, B = 2 * (|(C1 : ℝ)| * H1) + 6 * (|(C2 : ℝ)| * H2) := ⟨_, rfl⟩
  obtain ⟨g, eg⟩ : ∃ B : ℝ, B = |(G1 : ℝ)| + |(G2 : ℝ)| := ⟨_, rfl⟩
  obtain ⟨F0, eF0⟩ : ∃ B : ℝ, B = A * N - 134217728 * (B1 * C1 + B2 * C2) := ⟨_, rfl⟩
  obtain ⟨F1, eF1⟩ : ∃ B : ℝ, B = A * (2 * (C1 * H1)) + dr * (G1 * N) - 134217728 * (B1 * H1 + G1 * WC) := ⟨_, rfl⟩
  obtain ⟨F2, eF2⟩ : ∃ B : ℝ, B = A * (6 * (C2 * H2)) + dr * (G2 * N) - 134217728 * (B2 * H2 + G2 * WC) := ⟨_, rfl⟩
  obtain ⟨Re, eRe⟩ : ∃ B : ℝ, B = A * q + dr * (g * (l + q)) + 134217728 * (g * (|(W1 : ℝ)| * H1 + |(W2 : ℝ)| * H2)) := ⟨_, rfl⟩
  have hA' : 0 ≤ A := by rw [eA]; exact_mod_cast hA
  have hdr' : (0 : ℝ) ≤ dr := by exact_mod_cast hdr
  have hH1' : (0 : ℝ) ≤ H1 := by exact_mod_cast hH1
  have hH2' : (0 : ℝ) ≤ H2 := by exact_mod_cast hH2
  have hF' : F0 + |F1| + |F2| + Re ≤ 0 := by
    rw [eF0, eF1, eF2, eRe, eA, eN, eB1, eB2, eWC, eq, el, eg]
    have := (Int.cast_le (R := ℝ)).2 hF
    push_cast at this
    simpa only [Nat.cast_natAbs, Int.cast_abs] using this
  -- the value at the place
  obtain ⟨p, ep⟩ : ∃ B : ℝ, B = U + G1 * ξ1 + G2 * ξ2 := ⟨_, rfl⟩
  obtain ⟨Gx, eGx⟩ : ∃ B : ℝ, B = G1 * ξ1 + G2 * ξ2 := ⟨_, rfl⟩
  have hGx : |Gx| ≤ g := by
    rw [eGx, eg]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul] <;> exact mul_le_of_le_one_right (abs_nonneg _) (by assumption)
  have hx1 : ξ1 ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h1
  have hx2 : ξ2 ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h2
  obtain ⟨Q, eQ⟩ : ∃ B : ℝ, B = (H1 : ℝ) ^ 2 * ξ1 ^ 2 + 3 * (H2 : ℝ) ^ 2 * ξ2 ^ 2 := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [eQ]; positivity
  have hQ : Q ≤ q := by
    rw [eQ, eq]
    calc (H1 : ℝ) ^ 2 * ξ1 ^ 2 + 3 * (H2 : ℝ) ^ 2 * ξ2 ^ 2 ≤ (H1 : ℝ) ^ 2 * 1 + 3 * (H2 : ℝ) ^ 2 * 1 := by gcongr
      _ = _ := by ring
  obtain ⟨Lx, eLx⟩ : ∃ B : ℝ, B = 2 * ((C1 : ℝ) * H1) * ξ1 + 6 * ((C2 : ℝ) * H2) * ξ2 := ⟨_, rfl⟩
  have hL : |Lx + Q| ≤ l + q := by
    refine (abs_add_le _ _).trans (add_le_add ?_ (by rw [abs_of_nonneg hQ0]; exact hQ))
    rw [eLx, el]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hH1', abs_two]
      have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * (|(C1 : ℝ)| * H1) by positivity); linarith
    · rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hH2', show |(6 : ℝ)| = 6 by norm_num]
      have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 6 * (|(C2 : ℝ)| * H2) by positivity); linarith
  have hWx : |(W1 : ℝ) * H1 * ξ1 + W2 * H2 * ξ2| ≤ |(W1 : ℝ)| * H1 + |(W2 : ℝ)| * H2 := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_of_nonneg hH1']; exact mul_le_of_le_one_right (by positivity) h1
    · rw [abs_mul, abs_mul, abs_of_nonneg hH2']; exact mul_le_of_le_one_right (by positivity) h2
  have eP : Dξ C1 C2 H1 H2 V1 V2 W1 W2 r dr ξ1 ξ2 p = F0 + F1 * ξ1 + F2 * ξ2 + A * Q + dr * Gx * (Lx + Q) - 134217728 * Gx * (W1 * H1 * ξ1 + W2 * H2 * ξ2) := by
    rw [ep, eF0, eF1, eF2, eA, eN, eB1, eB2, eWC, eQ, eGx, eLx]; unfold Dξ; ring
  have k1 := mul_le_abs (a := F1) h1
  have k2 := mul_le_abs (a := F2) h2
  have k3 : A * Q ≤ A * q := mul_le_mul_of_nonneg_left hQ hA'
  have k4 : dr * Gx * (Lx + Q) ≤ dr * (g * (l + q)) := by
    have : Gx * (Lx + Q) ≤ g * (l + q) := by
      calc Gx * (Lx + Q) ≤ |Gx * (Lx + Q)| := le_abs_self _
        _ = |Gx| * |Lx + Q| := abs_mul _ _
        _ ≤ g * (l + q) := mul_le_mul hGx hL (abs_nonneg _) ((abs_nonneg _).trans hGx)
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left this hdr'
  have k5 : -(134217728 * Gx * (W1 * H1 * ξ1 + W2 * H2 * ξ2)) ≤ 134217728 * (g * (|(W1 : ℝ)| * H1 + |(W2 : ℝ)| * H2)) := by
    have : -(Gx * (W1 * H1 * ξ1 + W2 * H2 * ξ2)) ≤ g * (|(W1 : ℝ)| * H1 + |(W2 : ℝ)| * H2) := by
      calc -(Gx * (W1 * H1 * ξ1 + W2 * H2 * ξ2)) ≤ |Gx * (W1 * H1 * ξ1 + W2 * H2 * ξ2)| := neg_le_abs _
        _ = |Gx| * |(W1 : ℝ) * H1 * ξ1 + W2 * H2 * ξ2| := abs_mul _ _
        _ ≤ g * (|(W1 : ℝ)| * H1 + |(W2 : ℝ)| * H2) := mul_le_mul hGx hWx (abs_nonneg _) ((abs_nonneg _).trans hGx)
    linarith
  have hP : Dξ C1 C2 H1 H2 V1 V2 W1 W2 r dr ξ1 ξ2 p ≤ 0 := by
    rw [eP]; rw [eRe] at hF'; linarith
  -- the slope in `μ`
  obtain ⟨S0, eS0⟩ : ∃ B : ℝ, B = dr * N - 134217728 * WC := ⟨_, rfl⟩
  obtain ⟨a1, ea1⟩ : ∃ B : ℝ, B = dr * (2 * ((C1 : ℝ) * H1)) - 134217728 * (W1 * H1) := ⟨_, rfl⟩
  obtain ⟨a2, ea2⟩ : ∃ B : ℝ, B = dr * (6 * ((C2 : ℝ) * H2)) - 134217728 * (W2 * H2) := ⟨_, rfl⟩
  have eS : Dξ C1 C2 H1 H2 V1 V2 W1 W2 r dr ξ1 ξ2 μ = Dξ C1 C2 H1 H2 V1 V2 W1 W2 r dr ξ1 ξ2 p + (μ - p) * (S0 + a1 * ξ1 + a2 * ξ2 + dr * Q) := by
    rw [eS0, ea1, ea2, eN, eWC, eQ]; unfold Dξ; ring
  have hS' : |a1| + |a2| + dr * q < (if up then S0 else -S0) := by
    have := (Int.cast_lt (R := ℝ)).2 hS
    rw [ea1, ea2, eq, eS0, eN, eWC]
    cases up
    · simp only [Bool.false_eq_true, if_false] at this ⊢
      push_cast at this
      simpa only [Nat.cast_natAbs, Int.cast_abs] using this
    · simp only [if_true] at this ⊢
      push_cast at this
      simpa only [Nat.cast_natAbs, Int.cast_abs] using this
  have j1 := mul_le_abs (a := a1) h1
  have j2 := mul_le_abs (a := a2) h2
  have j1' : -(a1 * ξ1) ≤ |a1| := by have := mul_le_abs (a := a1) (ξ := -ξ1) (by rwa [abs_neg]); linarith
  have j2' : -(a2 * ξ2) ≤ |a2| := by have := mul_le_abs (a := a2) (ξ := -ξ2) (by rwa [abs_neg]); linarith
  have dQ : dr * Q ≤ dr * q := mul_le_mul_of_nonneg_left hQ hdr'
  have dQ0 : 0 ≤ dr * Q := mul_nonneg hdr' hQ0
  rw [eS]
  cases up
  · simp only [Bool.false_eq_true, if_false] at hμ hS'
    have k6 : S0 + a1 * ξ1 + a2 * ξ2 + dr * Q < 0 := by linarith
    have k7 : 0 < μ - p := by rw [ep]; linarith
    have := mul_neg_of_pos_of_neg k7 k6
    linarith
  · simp only [if_true] at hμ hS'
    have k6 : 0 < S0 + a1 * ξ1 + a2 * ξ2 + dr * Q := by linarith
    have k7 : μ - p < 0 := by rw [ep]; linarith
    have := mul_neg_of_neg_of_pos k7 k6
    linarith
end SigmaFifteen.FarR.OneB
