import Solutions.Sigma15.NumTab2
/-!
# The numbers of a box: the real estimates

Scale `O = 2 ^ 28`. `q0 + q1 y - Q2 y²` is close to the square root of the level, and its product with the quadratic Taylor polynomial of the direction is close to the point.
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open Complex

theorem mul_abs_le {d m : ℝ} (hm : |m| ≤ 1) : |d * m| ≤ |d| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hm

/-- a polynomial of degree 2 in both variables -/
theorem poly9 {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (d1 d2 d3 d4 d5 d6 d7 d8 d9 : ℝ) :
    |d1 + d2 * x + d3 * y + d4 * x ^ 2 + d5 * (x * y) + d6 * y ^ 2 + d7 * (x * y ^ 2) + d8 * (x ^ 2 * y) + d9 * (x ^ 2 * y ^ 2)| ≤
      |d1| + |d2| + |d3| + |d4| + |d5| + |d6| + |d7| + |d8| + |d9| := by
  have x2 : |x ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hx
  have y2 : |y ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hy
  have mm : ∀ {a b : ℝ}, |a| ≤ 1 → |b| ≤ 1 → |a * b| ≤ 1 := fun h h' => by rw [abs_mul]; exact mul_le_one₀ h (abs_nonneg _) h'
  have h2 := abs_le.1 (mul_abs_le (d := d2) hx)
  have h3 := abs_le.1 (mul_abs_le (d := d3) hy)
  have h4 := abs_le.1 (mul_abs_le (d := d4) x2)
  have h5 := abs_le.1 (mul_abs_le (d := d5) (mm hx hy))
  have h6 := abs_le.1 (mul_abs_le (d := d6) y2)
  have h7 := abs_le.1 (mul_abs_le (d := d7) (mm hx y2))
  have h8 := abs_le.1 (mul_abs_le (d := d8) (mm x2 hy))
  have h9 := abs_le.1 (mul_abs_le (d := d9) (mm x2 y2))
  have h1 := abs_le.1 (le_refl |d1|)
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2, h7.1, h7.2, h8.1, h8.2, h9.1, h9.2]

/-- **The distance**: a polynomial whose square is close to the level. -/
theorem box_dist {m w y q0 q1 Q2 e : ℝ} (hy : |y| ≤ 1) (hσ : 1 ≤ m + w * y) (h1 : 0 ≤ q1) (h2 : 0 ≤ Q2) (h0 : q1 + Q2 ≤ q0)
    (h : |q0 ^ 2 - m * 2 ^ 56| + |2 * q0 * q1 - w * 2 ^ 56| + |q1 ^ 2 - 2 * q0 * Q2| + 2 * q1 * Q2 + Q2 ^ 2 ≤ e * (q0 - q1 - Q2 + 2 ^ 28)) :
    |√(m + w * y) - (q0 + q1 * y - Q2 * y ^ 2) / 2 ^ 28| ≤ e / 2 ^ 28 ∧ 0 ≤ q0 + q1 * y - Q2 * y ^ 2 ∧ q0 + q1 * y - Q2 * y ^ 2 ≤ q0 + q1 := by
  have y1 := abs_le.1 hy
  have y2 : y ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hy
  have y3 : |y ^ 3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hy
  have a1 : q1 * y ≤ q1 := mul_le_of_le_one_right h1 y1.2
  have a1' : -q1 ≤ q1 * y := by nlinarith
  have a2 : Q2 * y ^ 2 ≤ Q2 := mul_le_of_le_one_right h2 y2
  have a2' : 0 ≤ Q2 * y ^ 2 := by positivity
  obtain ⟨p, hp⟩ : ∃ p, p = q0 + q1 * y - Q2 * y ^ 2 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = √(m + w * y) := ⟨_, rfl⟩
  have s2 : s ^ 2 = m + w * y := by rw [hs]; exact Real.sq_sqrt (by linarith)
  have s1 : 1 ≤ s := by rw [hs]; exact Real.one_le_sqrt.2 hσ
  rw [← hp, ← hs]
  refine ⟨?_, by linarith, by linarith⟩
  have k : |p ^ 2 - s ^ 2 * 2 ^ 56| ≤ e * (q0 - q1 - Q2 + 2 ^ 28) := by
    refine le_trans ?_ h
    have e1 : p ^ 2 - s ^ 2 * 2 ^ 56 = (q0 ^ 2 - m * 2 ^ 56) + (2 * q0 * q1 - w * 2 ^ 56) * y + (q1 ^ 2 - 2 * q0 * Q2) * y ^ 2 + (-(2 * q1 * Q2)) * y ^ 3 + Q2 ^ 2 * (y ^ 2 * y ^ 2) := by
      rw [hp, s2]; ring
    have b1 := abs_le.1 (le_refl |q0 ^ 2 - m * 2 ^ 56|)
    have b2 := abs_le.1 (mul_abs_le (d := 2 * q0 * q1 - w * 2 ^ 56) hy)
    have b3 := abs_le.1 (mul_abs_le (d := q1 ^ 2 - 2 * q0 * Q2) (m := y ^ 2) (by rw [abs_of_nonneg (sq_nonneg _)]; exact y2))
    have b4 := abs_le.1 (mul_abs_le (d := -(2 * q1 * Q2)) y3)
    have b5 : Q2 ^ 2 * (y ^ 2 * y ^ 2) ≤ Q2 ^ 2 := mul_le_of_le_one_right (sq_nonneg _) (mul_le_one₀ y2 (sq_nonneg _) y2)
    have b6 : 0 ≤ Q2 ^ 2 * (y ^ 2 * y ^ 2) := by positivity
    rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * q1 * Q2)] at b4
    rw [e1, abs_le]; constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2]
  have p0 : q0 - q1 - Q2 ≤ p := by linarith
  have T : 0 < p + s * 2 ^ 28 := by nlinarith
  have e0 : 0 ≤ e := by
    by_contra hh
    have : 0 < q0 - q1 - Q2 + 2 ^ 28 := by linarith
    have := mul_neg_of_neg_of_pos (not_le.1 hh) this
    linarith [abs_nonneg (p ^ 2 - s ^ 2 * 2 ^ 56)]
  have f : |p - s * 2 ^ 28| * (p + s * 2 ^ 28) ≤ e * (p + s * 2 ^ 28) := by
    rw [← abs_of_pos T, ← abs_mul, abs_of_pos T, show (p - s * 2 ^ 28) * (p + s * 2 ^ 28) = p ^ 2 - s ^ 2 * 2 ^ 56 by ring]
    exact k.trans (mul_le_mul_of_nonneg_left (by linarith) e0)
  have g := le_of_mul_le_mul_right f T
  rw [abs_sub_comm, show p / 2 ^ 28 - s = (p - s * 2 ^ 28) / 2 ^ 28 by ring, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 28)]
  exact div_le_div_of_nonneg_right g (by positivity)

/-- **The direction**: table entry times the quadratic Taylor polynomial. -/
theorem box_dir {c s th α t x : ℝ} (hc : |c - 2 ^ 28 * Real.cos α| ≤ 1) (hs : |s - 2 ^ 28 * Real.sin α| ≤ 1) (h0 : 0 ≤ th) (h1 : th ≤ 2 ^ 26)
    (ht : |t - th / 2 ^ 28| ≤ 3 / 5 / 2 ^ 28) (hx : |x| ≤ 1) :
    ‖(⟨c / 2 ^ 28, s / 2 ^ 28⟩ : ℂ) * ⟨1 - (th / 2 ^ 28 * x) ^ 2 / 2, th / 2 ^ 28 * x⟩ - ee (α + t * x)‖ ≤ (3 * 2 ^ 57 + th ^ 3 / 3 + th ^ 4 / 2 ^ 31) / 2 ^ 85 := by
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = th / 2 ^ 28 := ⟨_, rfl⟩
  have τ0 : 0 ≤ τ := by rw [hτ]; positivity
  have τ1 : τ ≤ 1 / 4 := by rw [hτ]; linarith
  rw [← hτ] at ht ⊢
  have θ : |τ * x| ≤ τ := by rw [abs_mul, abs_of_nonneg τ0]; exact mul_le_of_le_one_right τ0 hx
  have θ1 : |τ * x| ≤ 1 / 4 := θ.trans τ1
  have n1 : ‖(⟨c / 2 ^ 28, s / 2 ^ 28⟩ : ℂ) - ee α‖ ≤ 3 / 2 / 2 ^ 28 := by
    refine (cx_le (a := _ - _) (b := _ - _) (by positivity)).2 ?_
    have a := abs_le.1 hc; have b := abs_le.1 hs
    have a1 := sq_le_sq' (a := c / 2 ^ 28 - Real.cos α) (b := 1 / 2 ^ 28) (by linarith) (by linarith)
    have b1 := sq_le_sq' (a := s / 2 ^ 28 - Real.sin α) (b := 1 / 2 ^ 28) (by linarith) (by linarith)
    exact (add_le_add a1 b1).trans (by norm_num)
  have n2 : ‖(⟨1 - (τ * x) ^ 2 / 2, τ * x⟩ : ℂ)‖ ≤ 11 / 10 := by
    refine (cx_le (by norm_num)).2 ?_
    have : |τ * x| ^ 4 ≤ (1 / 4) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) θ1 4
    rw [show |τ * x| ^ 4 = (τ * x) ^ 4 by rw [← abs_pow]; exact abs_of_nonneg (by positivity)] at this
    rw [show (1 - (τ * x) ^ 2 / 2) ^ 2 + (τ * x) ^ 2 = 1 + (τ * x) ^ 4 / 4 by ring]; linarith
  have n3 : ‖ee (τ * x) - ⟨1 - (τ * x) ^ 2 / 2, τ * x⟩‖ ≤ τ ^ 3 / 6 + τ ^ 4 / 16 := by
    refine (ee_taylor3 (by linarith)).trans ?_
    have := pow_le_pow_left₀ (abs_nonneg _) θ 3
    have := pow_le_pow_left₀ (abs_nonneg _) θ 4
    linarith
  have n4 : ‖ee (τ * x) - ee (t * x)‖ ≤ 9 / 10 / 2 ^ 28 := by
    refine (ee_sub _ _).trans ?_
    have : |τ * x - t * x| ≤ 3 / 5 / 2 ^ 28 := by
      rw [← sub_mul, abs_mul, abs_sub_comm]; exact (mul_le_of_le_one_right (abs_nonneg _) hx).trans ht
    linarith
  have m1 : ‖((⟨c / 2 ^ 28, s / 2 ^ 28⟩ : ℂ) - ee α) * ⟨1 - (τ * x) ^ 2 / 2, τ * x⟩‖ ≤ 3 / 2 / 2 ^ 28 * (11 / 10) := by
    rw [norm_mul]; exact mul_le_mul n1 n2 (norm_nonneg _) (by positivity)
  have m2 : ‖ee α * (ee (τ * x) - ⟨1 - (τ * x) ^ 2 / 2, τ * x⟩)‖ ≤ τ ^ 3 / 6 + τ ^ 4 / 16 := by rw [norm_mul, norm_ee, one_mul]; exact n3
  have m3 : ‖ee α * (ee (τ * x) - ee (t * x))‖ ≤ 9 / 10 / 2 ^ 28 := by rw [norm_mul, norm_ee, one_mul]; exact n4
  have e1 : (⟨c / 2 ^ 28, s / 2 ^ 28⟩ : ℂ) * ⟨1 - (τ * x) ^ 2 / 2, τ * x⟩ - ee (α + t * x) =
      ((⟨c / 2 ^ 28, s / 2 ^ 28⟩ : ℂ) - ee α) * ⟨1 - (τ * x) ^ 2 / 2, τ * x⟩ - ee α * (ee (τ * x) - ⟨1 - (τ * x) ^ 2 / 2, τ * x⟩) + ee α * (ee (τ * x) - ee (t * x)) := by
    rw [ee_add]; ring
  rw [e1]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ((add_le_add (add_le_add m1 m2) m3).trans ?_))
  have g : (3 * 2 ^ 57 + th ^ 3 / 3 + th ^ 4 / 2 ^ 31) / 2 ^ 85 = 3 / 2 ^ 28 + (τ ^ 3 / 6 + τ ^ 4 / 16) := by rw [hτ]; ring
  rw [g]; linarith

/-- **The point**: `X` and `Y` have the signs of a direction between `0` and `30` degrees. -/
theorem box_point {q u p e Z E c s th x y q0 q1 Q2 X0 X1 X2 X3 X4 X5 Y0 Y1 Y2 Y3 Y4 Y5 eY : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hp : p = q0 + q1 * y - Q2 * y ^ 2) (hq : |q - p / 2 ^ 28| ≤ e / 2 ^ 28) (p0 : 0 ≤ p) (p1 : p ≤ q0 + q1)
    (hd : ‖(⟨c / 2 ^ 28, s / 2 ^ 28⟩ : ℂ) * ⟨1 - (th / 2 ^ 28 * x) ^ 2 / 2, th / 2 ^ 28 * x⟩ - ee u‖ ≤ Z / 2 ^ 85) (hE : 0 ≤ E)
    (hR : (|q0 * c * 2 ^ 57 - 2 ^ 85 * X0| + |q0 * s * (2 ^ 29 * th) - 2 ^ 85 * X1| + |q1 * c * 2 ^ 57 - 2 ^ 85 * X2| + |q0 * c * th ^ 2 - 2 ^ 85 * X3| +
        |q1 * s * (2 ^ 29 * th) - 2 ^ 85 * X4| + |Q2 * c * 2 ^ 57 - 2 ^ 85 * X5| + |Q2 * s * (2 ^ 29 * th)| + |q1 * c * th ^ 2| + |Q2 * c * th ^ 2|) ^ 2 +
      (|q0 * s * 2 ^ 57 - 2 ^ 85 * Y0| + |q0 * c * (2 ^ 29 * th) - 2 ^ 85 * Y1| + |q1 * s * 2 ^ 57 - 2 ^ 85 * Y2| + |q0 * s * th ^ 2 - 2 ^ 85 * Y3| +
        |q1 * c * (2 ^ 29 * th) - 2 ^ 85 * Y4| + |Q2 * s * 2 ^ 57 - 2 ^ 85 * Y5| + |Q2 * c * (2 ^ 29 * th)| + |q1 * s * th ^ 2| + |Q2 * s * th ^ 2|) ^ 2 ≤ E ^ 2)
    (hT : 2 ^ 85 * e + (q0 + q1) * Z + E ≤ 2 ^ 85 * eY) :
    (q * Real.cos u - (X0 - X1 * x + X2 * y - X3 * x ^ 2 - X4 * (x * y) - X5 * y ^ 2) / 2 ^ 28) ^ 2 +
      (q * Real.sin u - (Y0 + Y1 * x + Y2 * y - Y3 * x ^ 2 + Y4 * (x * y) - Y5 * y ^ 2) / 2 ^ 28) ^ 2 ≤ (eY / 2 ^ 28) ^ 2 := by
  obtain ⟨V, hV⟩ : ∃ V : ℂ, V = (⟨c / 2 ^ 28, s / 2 ^ 28⟩ : ℂ) * ⟨1 - (th / 2 ^ 28 * x) ^ 2 / 2, th / 2 ^ 28 * x⟩ := ⟨_, rfl⟩
  rw [← hV] at hd
  obtain ⟨P, hP⟩ : ∃ P : ℂ, P = ⟨(X0 - X1 * x + X2 * y - X3 * x ^ 2 - X4 * (x * y) - X5 * y ^ 2) / 2 ^ 28, (Y0 + Y1 * x + Y2 * y - Y3 * x ^ 2 + Y4 * (x * y) - Y5 * y ^ 2) / 2 ^ 28⟩ := ⟨_, rfl⟩
  have k3 : ‖((p / 2 ^ 28 : ℝ) : ℂ) * V - P‖ ≤ E / 2 ^ 113 := by
    have r1 := poly9 hx hy (q0 * c * 2 ^ 57 - 2 ^ 85 * X0) (-(q0 * s * (2 ^ 29 * th) - 2 ^ 85 * X1)) (q1 * c * 2 ^ 57 - 2 ^ 85 * X2) (-(q0 * c * th ^ 2 - 2 ^ 85 * X3))
      (-(q1 * s * (2 ^ 29 * th) - 2 ^ 85 * X4)) (-(Q2 * c * 2 ^ 57 - 2 ^ 85 * X5)) (Q2 * s * (2 ^ 29 * th)) (-(q1 * c * th ^ 2)) (Q2 * c * th ^ 2)
    have r2 := poly9 hx hy (q0 * s * 2 ^ 57 - 2 ^ 85 * Y0) (q0 * c * (2 ^ 29 * th) - 2 ^ 85 * Y1) (q1 * s * 2 ^ 57 - 2 ^ 85 * Y2) (-(q0 * s * th ^ 2 - 2 ^ 85 * Y3))
      (q1 * c * (2 ^ 29 * th) - 2 ^ 85 * Y4) (-(Q2 * s * 2 ^ 57 - 2 ^ 85 * Y5)) (-(Q2 * c * (2 ^ 29 * th))) (-(q1 * s * th ^ 2)) (Q2 * s * th ^ 2)
    simp only [abs_neg] at r1 r2
    have s1 := pow_le_pow_left₀ (abs_nonneg _) r1 2
    have s2 := pow_le_pow_left₀ (abs_nonneg _) r2 2
    rw [sq_abs] at s1 s2
    have := (add_le_add s1 s2).trans hR
    rw [hV, hP, show ((p / 2 ^ 28 : ℝ) : ℂ) = ⟨p / 2 ^ 28, 0⟩ from rfl]
    refine (cx_le (a := _ - _) (b := _ - _) (by positivity)).2 ?_
    simp only [Complex.mul_re, Complex.mul_im]
    rw [div_pow E, le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) this
    rw [hp]; ring
  have k1 : ‖((q - p / 2 ^ 28 : ℝ) : ℂ) * ee u‖ ≤ e / 2 ^ 28 := by rw [norm_mul, norm_ee, mul_one, Complex.norm_real]; exact hq
  have k2 : ‖((p / 2 ^ 28 : ℝ) : ℂ) * (V - ee u)‖ ≤ (q0 + q1) / 2 ^ 28 * (Z / 2 ^ 85) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul (div_le_div_of_nonneg_right p1 (by positivity)) hd (norm_nonneg _) (by linarith [div_le_div_of_nonneg_right (p0.trans p1) (by positivity : (0 : ℝ) ≤ 2 ^ 28)])
  have e1 : ((q : ℝ) : ℂ) * ee u - P = ((q - p / 2 ^ 28 : ℝ) : ℂ) * ee u - ((p / 2 ^ 28 : ℝ) : ℂ) * (V - ee u) + (((p / 2 ^ 28 : ℝ) : ℂ) * V - P) := by push_cast; ring
  have K : ‖((q : ℝ) : ℂ) * ee u - P‖ ≤ eY / 2 ^ 28 := by
    rw [e1]
    refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ((add_le_add (add_le_add k1 k2) k3).trans ?_))
    have : e / 2 ^ 28 + (q0 + q1) / 2 ^ 28 * (Z / 2 ^ 85) + E / 2 ^ 113 = (2 ^ 85 * e + (q0 + q1) * Z + E) / 2 ^ 113 := by ring
    rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have e2 : ((q : ℝ) : ℂ) * ee u - P = ⟨q * Real.cos u - (X0 - X1 * x + X2 * y - X3 * x ^ 2 - X4 * (x * y) - X5 * y ^ 2) / 2 ^ 28,
      q * Real.sin u - (Y0 + Y1 * x + Y2 * y - Y3 * x ^ 2 + Y4 * (x * y) - Y5 * y ^ 2) / 2 ^ 28⟩ := by
    rw [hP]; apply Complex.ext <;> simp [ee]
  rw [e2] at K
  exact (cx_le ((norm_nonneg _).trans K)).1 K
end SigmaFifteen.Num
