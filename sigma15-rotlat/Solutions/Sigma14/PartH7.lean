import Solutions.Sigma14.PartH5
/-!
# The coordinates of a point of an arc, as computed by the integer code
-/
set_option autoImplicit false
namespace SigmaFourteen.PartH

lemma land_M64 (x : ℕ) : Nat.land x M64 = x % 2 ^ 64 := by
  have : M64 = 2 ^ 64 - 1 := by norm_num [M64]
  rw [this]; exact Nat.and_two_pow_sub_one_eq_mod x 64

lemma Lm_circ_bd {c s σ r0 θ : ℝ} (hcs : c ^ 2 + 3 * s ^ 2 = 1) (hσ : σ ^ 2 = 1) (h0 : 0 ≤ r0) (h60 : r0 ≤ 60) :
    |(Lm c s σ (circ r0 θ)).1| ≤ 60 ∧ |(Lm c s σ (circ r0 θ)).2| ≤ 60 := by
  have h := Lm_nsq hcs hσ (circ r0 θ)
  rw [nsq_circ'] at h
  unfold nsq at h
  have hsq : r0 ^ 2 ≤ 60 ^ 2 := by nlinarith
  constructor
  · apply abs_le_of_sq_le_sq _ (by norm_num)
    nlinarith [sq_nonneg (Lm c s σ (circ r0 θ)).2]
  · apply abs_le_of_sq_le_sq _ (by norm_num)
    nlinarith [sq_nonneg (Lm c s σ (circ r0 θ)).1]

/-- one coordinate -/
lemma yk_coord {R0 lpa lna lpb lnb O cf sf : ℕ} {La Lb θ Pc : ℝ} (hR : R0 ≤ 60 * 2 ^ 40)
    (h1 : lpa < 16) (h2 : lna < 16) (h3 : lpb < 16) (h4 : lnb < 16) (hO : 64 * 2 ^ 46 ≤ O)
    (hla : (lpa : ℝ) - lna = 2 * La) (hlb : (lpb : ℝ) - lnb = 2 * Lb) (hL : |La| + |Lb| ≤ 2)
    (hcf : |(cf : ℝ) / 2 ^ 60 - Real.cos θ| ≤ 1 / 2 ^ 55) (hsf : |(sf : ℝ) / 2 ^ 60 - Real.sin θ / √3| ≤ 1 / 2 ^ 55)
    (hP : |Pc| ≤ 60) (hPe : Pc = (R0 : ℝ) / 2 ^ 40 * (La * Real.cos θ + Lb * (Real.sin θ / √3))) :
    |((yk (coef (Nat.shiftLeft R0 5) lpa lna) (coef (Nat.shiftLeft R0 5) lpb lnb) O cf sf : ℕ) : ℝ) / 2 ^ 46 - ((O : ℝ) / 2 ^ 46 + Pc)| ≤ 1 / 2 ^ 45 ∧
    3 * 2 ^ 46 ≤ yk (coef (Nat.shiftLeft R0 5) lpa lna) (coef (Nat.shiftLeft R0 5) lpb lnb) O cf sf ∧
    yk (coef (Nat.shiftLeft R0 5) lpa lna) (coef (Nat.shiftLeft R0 5) lpb lnb) O cf sf ≤ O + 62 * 2 ^ 46 := by
  have hs := yk_spec hR h1 h2 h3 h4 hO hla hlb hL hcf hsf (by rw [← hPe]; exact hP)
  rw [← hPe] at hs
  set Y := yk (coef (Nat.shiftLeft R0 5) lpa lna) (coef (Nat.shiftLeft R0 5) lpb lnb) O cf sf
  refine ⟨hs, ?_, ?_⟩
  · have hO' : (64 : ℝ) * 2 ^ 46 ≤ O := by exact_mod_cast hO
    have hP' := abs_le.1 hP
    have hs' := abs_le.1 hs
    have : (3 : ℝ) * 2 ^ 46 ≤ Y := by
      have e : (Y : ℝ) = ((Y : ℝ) / 2 ^ 46) * 2 ^ 46 := by field_simp
      have e2 : ((O : ℝ) / 2 ^ 46) * 2 ^ 46 = O := by field_simp
      nlinarith [hs'.1, hs'.2, hP'.1, hP'.2, (by positivity : (0:ℝ) < 2 ^ 46)]
    exact_mod_cast this
  · have hP' := abs_le.1 hP
    have hs' := abs_le.1 hs
    have : (Y : ℝ) ≤ O + 62 * 2 ^ 46 := by
      have e : (Y : ℝ) = ((Y : ℝ) / 2 ^ 46) * 2 ^ 46 := by field_simp
      have e2 : ((O : ℝ) / 2 ^ 46) * 2 ^ 46 = O := by field_simp
      nlinarith [hs'.1, hs'.2, hP'.1, hP'.2, (by positivity : (0:ℝ) < 2 ^ 46)]
    exact_mod_cast this

end SigmaFourteen.PartH
