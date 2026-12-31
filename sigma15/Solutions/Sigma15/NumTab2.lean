import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic
/-!
# Points of the plane as complex numbers: Taylor polynomials of the circle
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open Complex

/-- the norm of a vector from its coordinates -/
theorem cx_le {a b r : ℝ} (hr : 0 ≤ r) : ‖(⟨a, b⟩ : ℂ)‖ ≤ r ↔ a ^ 2 + b ^ 2 ≤ r ^ 2 := by
  rw [← sq_le_sq₀ (norm_nonneg _) hr, ← Complex.normSq_eq_norm_sq, Complex.normSq_mk, ← sq, ← sq]
theorem cx_re {a b r : ℝ} (h : ‖(⟨a, b⟩ : ℂ)‖ ≤ r) : |a| ≤ r := (Complex.abs_re_le_norm ⟨a, b⟩).trans h
theorem cx_im {a b r : ℝ} (h : ‖(⟨a, b⟩ : ℂ)‖ ≤ r) : |b| ≤ r := (Complex.abs_im_le_norm ⟨a, b⟩).trans h
/-- the unit vector of an angle -/
def ee (t : ℝ) : ℂ := ⟨Real.cos t, Real.sin t⟩
theorem ee_eq (t : ℝ) : ee t = Complex.exp (t * I) := by
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re]; rfl
  · rw [Complex.exp_ofReal_mul_I_im]; rfl
theorem ee_add (s t : ℝ) : ee (s + t) = ee s * ee t := by rw [ee_eq, ee_eq, ee_eq, ← Complex.exp_add]; push_cast; ring_nf
theorem norm_ee (t : ℝ) : ‖ee t‖ = 1 := by rw [ee_eq, Complex.norm_exp_ofReal_mul_I]
theorem ee_zero : ee 0 = 1 := by simp [ee_eq]
/-- the unit vectors of two angles -/
theorem ee_sub (s t : ℝ) : ‖ee s - ee t‖ ≤ 3 / 2 * |s - t| := by
  have a := abs_le.1 (Real.abs_cos_sub_cos_le s t)
  have b := abs_le.1 (Real.abs_sin_sub_sin_le s t)
  refine (cx_le (a := Real.cos s - Real.cos t) (b := Real.sin s - Real.sin t) (by positivity)).2 ?_
  have a2 := sq_le_sq' a.1 a.2
  have b2 := sq_le_sq' b.1 b.2
  nlinarith [sq_nonneg |s - t|]

/-- degree 7 -/
theorem ee_taylor8 {t : ℝ} (ht : |t| ≤ 1) :
    ‖ee t - ⟨1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720, t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040⟩‖ ≤ |t| ^ 8 := by
  have hx : ‖(t : ℂ) * I‖ = |t| := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have := Complex.exp_bound (x := t * I) (by rw [hx]; exact ht) (n := 8) (by norm_num)
  rw [hx, ← ee_eq] at this
  have e : (∑ m ∈ Finset.range 8, ((t : ℂ) * I) ^ m / (m.factorial : ℂ)) =
      ⟨1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720, t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040⟩ := by
    rw [Complex.mk_eq_add_mul_I]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, mul_pow, Complex.I_sq, show I ^ 3 = -I by rw [pow_succ, I_sq]; ring,
      show I ^ 4 = 1 from I_pow_four, show I ^ 5 = I by rw [pow_succ, I_pow_four, one_mul], show I ^ 6 = -1 by rw [show 6 = 4 + 2 from rfl, pow_add, I_pow_four, I_sq, one_mul],
      show I ^ 7 = -I by rw [show 7 = 4 + 2 + 1 from rfl, pow_succ, pow_add, I_pow_four, I_sq]; ring]
    push_cast; ring
  rw [e] at this
  refine this.trans (mul_le_of_le_one_right (by positivity) ?_)
  norm_num [Nat.factorial]
/-- degree 2, with the error of the cubic term -/
theorem ee_taylor3 {t : ℝ} (ht : |t| ≤ 1) : ‖ee t - ⟨1 - t ^ 2 / 2, t⟩‖ ≤ |t| ^ 3 / 6 + |t| ^ 4 / 16 := by
  have hx : ‖(t : ℂ) * I‖ = |t| := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have := Complex.exp_bound (x := t * I) (by rw [hx]; exact ht) (n := 4) (by norm_num)
  rw [hx, ← ee_eq] at this
  have e : (∑ m ∈ Finset.range 4, ((t : ℂ) * I) ^ m / (m.factorial : ℂ)) = ⟨1 - t ^ 2 / 2, t⟩ + ⟨0, -(t ^ 3 / 6)⟩ := by
    rw [Complex.mk_eq_add_mul_I, Complex.mk_eq_add_mul_I]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, mul_pow, Complex.I_sq, show I ^ 3 = -I by rw [pow_succ, I_sq]; ring]
    push_cast; ring
  have c : ‖(⟨0, -(t ^ 3 / 6)⟩ : ℂ)‖ ≤ |t| ^ 3 / 6 := (cx_le (by positivity)).2 (le_of_eq (by
    rw [← abs_pow, div_pow, sq_abs]; ring))
  have t4 : 0 ≤ |t| ^ 4 := by positivity
  have f : |t| ^ 4 * (((4 : ℕ).succ : ℝ) * (((4 : ℕ).factorial : ℝ) * ((4 : ℕ) : ℝ))⁻¹) ≤ |t| ^ 4 / 16 := by norm_num [Nat.factorial]; linarith
  rw [e] at this
  calc _ = ‖(ee t - (⟨1 - t ^ 2 / 2, t⟩ + ⟨0, -(t ^ 3 / 6)⟩)) + ⟨0, -(t ^ 3 / 6)⟩‖ := by congr 1; ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := by linarith [this.trans f]
end SigmaFifteen.Num
