import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-!
# Rational enclosures of cosine and sine at the centers of boxes

`UV c s u τ`: the vector `(c, s)` is within `τ` (Euclidean) of `(cos u, sin u)`. The errors of a product of unit vectors add up, so a table of `N` multiples of a step costs `N` times
the error of a step, and a two-level table (coarse step, fine step, Taylor for the rest) three errors. All data are rational; roundings are checked as sums of two squares.
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Model

def UV (c s u τ : ℝ) : Prop := 0 ≤ τ ∧ (c - Real.cos u) ^ 2 + (s - Real.sin u) ^ 2 ≤ τ ^ 2

namespace UV
variable {c s u τ c' s' u' τ' : ℝ}

/-- the triangle inequality in the plane -/
theorem tri {a b a' b' τ τ' : ℝ} (h0 : 0 ≤ τ) (h0' : 0 ≤ τ') (h : a ^ 2 + b ^ 2 ≤ τ ^ 2) (h' : a' ^ 2 + b' ^ 2 ≤ τ' ^ 2) :
    (a + a') ^ 2 + (b + b') ^ 2 ≤ (τ + τ') ^ 2 := by
  have cs : (a * a' + b * b') ^ 2 ≤ (τ * τ') ^ 2 := by
    have h1 := mul_le_mul h h' (by positivity) (by positivity)
    nlinarith [sq_nonneg (a * b' - b * a')]
  have := (abs_le.1 (abs_le_of_sq_le_sq cs (mul_nonneg h0 h0'))).2
  nlinarith

theorem zero : UV 1 0 0 0 := ⟨le_rfl, by simp⟩

/-- **Addition**: `c² + s² ≤ 1` for one factor (rounding inwards). -/
theorem add (h : UV c s u τ) (h' : UV c' s' u' τ') (h1 : c ^ 2 + s ^ 2 ≤ 1) : UV (c * c' - s * s') (s * c' + c * s') (u + u') (τ + τ') := by
  refine ⟨add_nonneg h.1 h'.1, ?_⟩
  have e1 := Real.sin_sq_add_cos_sq u'
  have p : ((c - Real.cos u) * Real.cos u' - (s - Real.sin u) * Real.sin u') ^ 2 + ((s - Real.sin u) * Real.cos u' + (c - Real.cos u) * Real.sin u') ^ 2 ≤ τ ^ 2 := by
    have : ((c - Real.cos u) * Real.cos u' - (s - Real.sin u) * Real.sin u') ^ 2 + ((s - Real.sin u) * Real.cos u' + (c - Real.cos u) * Real.sin u') ^ 2 =
      (c - Real.cos u) ^ 2 + (s - Real.sin u) ^ 2 := by linear_combination ((c - Real.cos u) ^ 2 + (s - Real.sin u) ^ 2) * e1
    rw [this]; exact h.2
  have q : (c * (c' - Real.cos u') - s * (s' - Real.sin u')) ^ 2 + (s * (c' - Real.cos u') + c * (s' - Real.sin u')) ^ 2 ≤ τ' ^ 2 := by
    have : (c * (c' - Real.cos u') - s * (s' - Real.sin u')) ^ 2 + (s * (c' - Real.cos u') + c * (s' - Real.sin u')) ^ 2 =
      (c ^ 2 + s ^ 2) * ((c' - Real.cos u') ^ 2 + (s' - Real.sin u') ^ 2) := by ring
    rw [this]; exact (mul_le_of_le_one_left (by positivity) h1).trans h'.2
  have := tri h.1 h'.1 p q
  rw [Real.cos_add, Real.sin_add]
  refine le_trans (le_of_eq ?_) this
  ring

/-- **Rounding** -/
theorem round (h : UV c s u τ) {ρ : ℝ} (hρ : 0 ≤ ρ) (h' : (c' - c) ^ 2 + (s' - s) ^ 2 ≤ ρ ^ 2) : UV c' s' u (τ + ρ) := by
  refine ⟨add_nonneg h.1 hρ, le_trans (le_of_eq ?_) (tri h.1 hρ h.2 h')⟩
  ring

theorem mono (h : UV c s u τ) (hτ : τ ≤ τ') : UV c s u τ' := ⟨h.1.trans hτ, h.2.trans (pow_le_pow_left₀ h.1 hτ 2)⟩

theorem neg (h : UV c s u τ) : UV c (-s) (-u) τ := ⟨h.1, by
  rw [Real.cos_neg, Real.sin_neg]; refine le_trans (le_of_eq ?_) h.2; ring⟩

/-- another angle: `π k / N` against a rational number -/
theorem angle (h : UV c s u τ) {v η : ℝ} (hv : |u - v| ≤ η) : UV c s v (τ + 2 * η) := by
  have η0 : 0 ≤ η := (abs_nonneg _).trans hv
  have a := (Real.abs_cos_sub_cos_le u v).trans hv
  have b := (Real.abs_sin_sub_sin_le u v).trans hv
  refine ⟨by linarith [h.1], le_trans (le_of_eq ?_) (tri (a' := Real.cos u - Real.cos v) (b' := Real.sin u - Real.sin v) (τ' := 2 * η) h.1 (by linarith) h.2 ?_)⟩
  · ring
  · have a2 := sq_le_sq' (abs_le.1 a).1 (abs_le.1 a).2
    have b2 := sq_le_sq' (abs_le.1 b).1 (abs_le.1 b).2
    nlinarith [sq_nonneg η]

/-- **A small angle**, by Taylor polynomials -/
theorem small {t : ℝ} (ht : |t| ≤ 1) : UV (1 - t ^ 2 / 2) (t - t ^ 3 / 6) t (|t| ^ 4 * (1 / 16)) := by
  have a := Real.cos_bound ht
  have b := Real.sin_bound ht
  have t0 := abs_nonneg t
  have t4 : 0 ≤ |t| ^ 4 := by positivity
  have t5 : |t| ^ 5 ≤ |t| ^ 4 := pow_le_pow_of_le_one t0 ht (by norm_num)
  refine ⟨by positivity, ?_⟩
  have a2 : (1 - t ^ 2 / 2 - Real.cos t) ^ 2 ≤ (|t| ^ 4 * (5 / 96)) ^ 2 := by
    have := abs_le.1 a; exact sq_le_sq' (by linarith) (by linarith)
  have b2 : (t - t ^ 3 / 6 - Real.sin t) ^ 2 ≤ (|t| ^ 4 / 100) ^ 2 := by
    have := abs_le.1 b; exact sq_le_sq' (by linarith) (by linarith)
  nlinarith [sq_nonneg (|t| ^ 4)]

/-- **The table**: multiples of a step, every entry the rounded product of the last one with the step. -/
theorem table {N : ℕ} {C S : ℕ → ℝ} {c s u τ ρ : ℝ} (h : UV c s u τ) (hρ : 0 ≤ ρ) (h0 : C 0 = 1 ∧ S 0 = 0) (h1 : ∀ k < N, C k ^ 2 + S k ^ 2 ≤ 1)
    (hs : ∀ k < N, (C (k + 1) - (C k * c - S k * s)) ^ 2 + (S (k + 1) - (S k * c + C k * s)) ^ 2 ≤ ρ ^ 2) : ∀ k ≤ N, UV (C k) (S k) (k * u) (k * (τ + ρ)) := by
  intro k
  induction k with
  | zero => intro _; rw [h0.1, h0.2]; simpa using zero
  | succ k ih =>
    intro hk
    have := ((ih (by omega)).add h (h1 k (by omega))).round hρ (hs k (by omega))
    rw [show ((k + 1 : ℕ) : ℝ) * u = k * u + u by push_cast; ring, show ((k + 1 : ℕ) : ℝ) * (τ + ρ) = k * (τ + ρ) + τ + ρ by push_cast; ring]
    exact this

/-- the form that `hw_model` and `Near.cos` use -/
theorem sum_abs (h : UV c s u τ) : |c - Real.cos u| + |s - Real.sin u| ≤ 3 / 2 * τ := by
  have a := sq_abs (c - Real.cos u)
  have b := sq_abs (s - Real.sin u)
  have := h.2
  have h0 := h.1
  refine (abs_le_of_sq_le_sq' (a := |c - Real.cos u| + |s - Real.sin u|) ?_ (by linarith)).2
  nlinarith [sq_nonneg (|c - Real.cos u| - |s - Real.sin u|), sq_nonneg τ]

/-- the tangent, for `Density.mean_wid_tan` -/
theorem tan (h : UV c s u τ) {T e m : ℝ} (hm : 0 < m) (hc : m + τ ≤ c) (he : |T * c - s| + (|T| + 1) * τ ≤ e * m) : |Real.tan u - T| ≤ e := by
  have h2 := h.2
  have a : |c - Real.cos u| ≤ τ := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (s - Real.sin u)]) h.1
  have b : |s - Real.sin u| ≤ τ := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (c - Real.cos u)]) h.1
  have c0 : m ≤ Real.cos u := by linarith [(abs_le.1 a).2]
  have c1 : 0 < Real.cos u := hm.trans_le c0
  have e0 : 0 ≤ e := by
    by_contra hh
    have := mul_neg_of_neg_of_pos (not_le.1 hh) hm
    have : 0 ≤ (|T| + 1) * τ := mul_nonneg (by positivity) h.1
    linarith [abs_nonneg (T * c - s)]
  have k : |Real.sin u - T * Real.cos u| ≤ e * m := by
    have x : |T * (c - Real.cos u)| ≤ |T| * τ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left a (abs_nonneg _)
    have y := abs_add_le (-(T * c - s) + T * (c - Real.cos u)) (-(s - Real.sin u))
    have z := abs_add_le (-(T * c - s)) (T * (c - Real.cos u))
    rw [abs_neg] at y z
    rw [show Real.sin u - T * Real.cos u = -(T * c - s) + T * (c - Real.cos u) + -(s - Real.sin u) by ring]
    linarith
  rw [Real.tan_eq_sin_div_cos, show Real.sin u / Real.cos u - T = (Real.sin u - T * Real.cos u) / Real.cos u by field_simp, abs_div, abs_of_pos c1, div_le_iff₀ c1]
  exact k.trans (mul_le_mul_of_nonneg_left c0 e0)

end UV
end SigmaFifteen.Model
