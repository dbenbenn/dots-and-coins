import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
/-! Part B6: the second-order bound of one angular term, over the reals. -/
namespace SigmaFourteen.PartB

theorem abs_mul_le {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

/-- quadratic remainder of the numerator of `δ` -/
theorem pq_bound {ξ η ζ c Hx Hy Hw : ℝ} (hc : |c| ≤ 1) (hx : |ξ| ≤ Hx) (hy : |η| ≤ Hy) (hw : |ζ| ≤ Hw) :
    |ξ ^ 2 + η ^ 2 - ζ ^ 2 - 2 * c * ξ * η| ≤ (Hx + Hy) ^ 2 + Hw ^ 2 := by
  have h1 : ξ ^ 2 ≤ Hx ^ 2 := by rw [← sq_abs ξ]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have h2 : η ^ 2 ≤ Hy ^ 2 := by rw [← sq_abs η]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  have h3 : ζ ^ 2 ≤ Hw ^ 2 := by rw [← sq_abs ζ]; exact pow_le_pow_left₀ (abs_nonneg _) hw 2
  have h4 := abs_mul_le hc (abs_mul_le hx hy)
  have h5 := abs_le.1 h4
  have h6 : 0 ≤ Hx * Hy := mul_nonneg ((abs_nonneg _).trans hx) ((abs_nonneg _).trans hy)
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg ξ, sq_nonneg η, sq_nonneg ζ, h5.1, h5.2]

section
variable {X Y W Hx Hy Hw ξ η ζ c δ pq : ℝ}

/-- one-sided bounds of `δ` -/
theorem delta_le (hX : Hx < X) (hY : Hy < Y) (hc : |c| ≤ 1) (hx : |ξ| ≤ Hx) (hy : |η| ≤ Hy) (hw : |ζ| ≤ Hw) (hW : 0 ≤ W)
    (hδ : δ * (2 * (X + ξ) * (Y + η)) = (X + ξ) ^ 2 + (Y + η) ^ 2 - (W + ζ) ^ 2 - 2 * c * (X + ξ) * (Y + η))
    (hpq : (Hx + Hy) ^ 2 + Hw ^ 2 ≤ pq) {s : ℝ} (hs : s = 1 ∨ s = -1) {r : ℝ} (hr : 0 ≤ r)
    (h : s * (X ^ 2 + Y ^ 2 - W ^ 2 - 2 * c * X * Y) + (2 * |X - c * Y| * Hx + 2 * |Y - c * X| * Hy + 2 * W * Hw + pq)
      ≤ r * (2 * (X - Hx) * (Y - Hy))) : s * δ ≤ r := by
  have hx' := abs_le.1 hx; have hy' := abs_le.1 hy
  have hq := abs_le.1 (pq_bound hc hx hy hw)
  have p1 := abs_le.1 (abs_mul_le (le_refl |X - c * Y|) hx)
  have p2 := abs_le.1 (abs_mul_le (le_refl |Y - c * X|) hy)
  have p3 := abs_le.1 (abs_mul_le (le_refl |W|) hw)
  rw [abs_of_nonneg hW] at p3
  have hpos : 0 < 2 * (X + ξ) * (Y + η) := by have : 0 < X + ξ := by linarith
                                              have : 0 < Y + η := by linarith
                                              positivity
  have hmono : 2 * (X - Hx) * (Y - Hy) ≤ 2 * (X + ξ) * (Y + η) := by
    have : (X - Hx) * (Y - Hy) ≤ (X + ξ) * (Y + η) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  have h1 : s * δ * (2 * (X + ξ) * (Y + η)) ≤ r * (2 * (X + ξ) * (Y + η)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hmono hr)
    refine le_trans (le_of_eq ?_ : _ ≤ s * (X ^ 2 + Y ^ 2 - W ^ 2 - 2 * c * X * Y) + s * (2 * ((X - c * Y) * ξ) + 2 * ((Y - c * X) * η) - 2 * (W * ζ)
      + (ξ ^ 2 + η ^ 2 - ζ ^ 2 - 2 * c * ξ * η))) ?_
    · rw [mul_assoc, hδ]; ring
    · refine le_trans (add_le_add_right ?_ _) h
      rcases hs with rfl | rfl <;> linarith [p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, hq.1, hq.2]
  exact le_of_mul_le_mul_right h1 hpos

/-- `δ` is close to an affine function -/
theorem delta_lin (hX : Hx < X) (hY : Hy < Y) (hc : |c| ≤ 1) (hx : |ξ| ≤ Hx) (hy : |η| ≤ Hy) (hw : |ζ| ≤ Hw)
    (hδ : δ * (2 * (X + ξ) * (Y + η)) = (X + ξ) ^ 2 + (Y + η) ^ 2 - (W + ζ) ^ 2 - 2 * c * (X + ξ) * (Y + η))
    (hpq : (Hx + Hy) ^ 2 + Hw ^ 2 ≤ pq) {r ν : ℝ} (hr : |δ| ≤ r) (hν : 2 * r * (Hx * Y + Hy * X + Hx * Hy) + pq ≤ ν * (2 * (X * Y))) :
    |δ - ((X ^ 2 + Y ^ 2 - W ^ 2 - 2 * c * X * Y) + 2 * (X - c * Y) * ξ + 2 * (Y - c * X) * η - 2 * W * ζ) / (2 * (X * Y))| ≤ ν := by
  have hx0 := (abs_nonneg _).trans hx; have hy0 := (abs_nonneg _).trans hy
  have hX0 : 0 < X := by linarith
  have hY0 : 0 < Y := by linarith
  have hXY : 0 < 2 * (X * Y) := by positivity
  have hq := pq_bound hc hx hy hw
  have e : δ - ((X ^ 2 + Y ^ 2 - W ^ 2 - 2 * c * X * Y) + 2 * (X - c * Y) * ξ + 2 * (Y - c * X) * η - 2 * W * ζ) / (2 * (X * Y))
      = ((ξ ^ 2 + η ^ 2 - ζ ^ 2 - 2 * c * ξ * η) - 2 * (δ * (ξ * Y + η * X + ξ * η))) / (2 * (X * Y)) := by
    rw [eq_div_iff hXY.ne', sub_mul, div_mul_cancel₀ _ hXY.ne']; linear_combination hδ
  rw [e, abs_div, abs_of_pos hXY, div_le_iff₀ hXY]
  refine le_trans (abs_sub _ _) ?_
  have h1 : |ξ * Y + η * X + ξ * η| ≤ Hx * Y + Hy * X + Hx * Hy := by
    have a1 := abs_mul_le hx (le_of_eq (abs_of_pos hY0)); have a2 := abs_mul_le hy (le_of_eq (abs_of_pos hX0)); have a3 := abs_mul_le hx hy
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add a1 a2)) a3)
  have h2 := abs_mul_le hr h1
  have h3 : |2 * (δ * (ξ * Y + η * X + ξ * η))| ≤ 2 * (r * (Hx * Y + Hy * X + Hx * Hy)) := by
    rw [abs_mul, abs_two]; linarith
  linarith

/-- the bound of a value `p` with a Taylor expansion at `δ = 0`; `D` is the slope used -/
theorem taylor_bound {p A0 A1 A2 A3 K ρ V1 E1 C r r1 r2 Z t R L ν : ℝ}
    (hp : p ≤ A0 + A1 * δ + A2 * δ ^ 2 / 2 + A3 * δ ^ 3 / 6 + K * δ ^ 4 / 24 + ρ) (h1 : δ ≤ r2) (h2 : -r1 ≤ δ) (hr1 : r1 ≤ r) (hr2 : r2 ≤ r)
    (hA1 : |A1 - V1| ≤ E1) (hC : 0 ≤ C) (hK : 0 ≤ K) (hA2 : A2 + |A3| * r / 3 + K * r ^ 2 / 12 ≤ C) (hZ : C * r / 2 + E1 ≤ Z)
    (ht1 : -1 ≤ t) (hR0 : 0 ≤ R) (hR1 : Z * (r1 * (1 + t)) ≤ R) (hR2 : t ≤ 1 → Z * (r2 * (1 - t)) ≤ R) (hL : |δ - L| ≤ ν) :
    p ≤ A0 + (V1 + Z * t) * L + |V1 + Z * t| * ν + R + ρ := by
  have hd : |δ| ≤ r := abs_le.2 ⟨by linarith, by linarith⟩
  have hd0 := abs_nonneg δ
  have hr0 : 0 ≤ r := hd0.trans hd
  have s1 : A2 * δ ^ 2 / 2 + A3 * δ ^ 3 / 6 + K * δ ^ 4 / 24 ≤ C * r / 2 * |δ| := by
    have a1 : A3 * δ ≤ |A3| * r := (le_abs_self _).trans (abs_mul_le le_rfl hd)
    have a2 : K * δ ^ 2 ≤ K * r ^ 2 := by
      rw [← sq_abs δ]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd0 hd 2) hK
    have a3 : A2 * δ ^ 2 / 2 + A3 * δ ^ 3 / 6 + K * δ ^ 4 / 24 = (A2 + A3 * δ / 3 + K * δ ^ 2 / 12) * (|δ| * |δ| / 2) := by
      rw [← sq, sq_abs]; ring
    rw [a3]
    calc (A2 + A3 * δ / 3 + K * δ ^ 2 / 12) * (|δ| * |δ| / 2) ≤ C * (|δ| * |δ| / 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ C * (r * |δ| / 2) := by gcongr
      _ = _ := by ring
  have s2 : A1 * δ ≤ V1 * δ + E1 * |δ| := by
    have := (le_abs_self _).trans (abs_mul_le hA1 (le_refl |δ|)); linarith
  have hE : 0 ≤ E1 := (abs_nonneg _).trans hA1
  have hZ0 : 0 ≤ Z := le_trans (by positivity) hZ
  have s3 : Z * |δ| ≤ Z * t * δ + R := by
    rcases abs_cases δ with ⟨e, h0⟩ | ⟨e, h0⟩ <;> rw [e]
    · rcases le_total t 1 with ht2 | ht2
      · have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ 1 - t)) hZ0; linarith [hR2 ht2]
      · have := mul_nonneg hZ0 (mul_nonneg h0 (by linarith : 0 ≤ t - 1)); linarith
    · have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith : -δ ≤ r1) (by linarith : 0 ≤ 1 + t)) hZ0; linarith
  have s4 : (C * r / 2 + E1) * |δ| ≤ Z * |δ| := mul_le_mul_of_nonneg_right hZ hd0
  have s5 : (V1 + Z * t) * (δ - L) ≤ |V1 + Z * t| * ν := (le_abs_self _).trans (abs_mul_le le_rfl hL)
  linarith
end
end SigmaFourteen.PartB
