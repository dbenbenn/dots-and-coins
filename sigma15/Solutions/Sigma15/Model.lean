import Solutions.Sigma15.Glue
/-!
# `del`: one quadratic model of `h = hw` for both ends of an arc

The ends of an arc are `φ ± h` with `φ`, `R` the direction and the distance of the center of the disk (tables per disk and box, independent of the distance `r`)
and `cos h = (r² + R² - q²) / (2 r R)`, `q = √σ`. `hw_model` turns finitely many inequalities about the coefficients into `|h - model| ≤ δ` on the whole box.
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Model
open Rule

/-- a quadratic model on the box -/
structure Q3 where
  (b x y z xx yy zz xy xz yz : ℝ)

namespace Q3
def lin (m : Q3) (x y z : ℝ) : ℝ := m.x * x + m.y * y + m.z * z
def quad (m : Q3) (x y z : ℝ) : ℝ := m.xx * x ^ 2 + m.yy * y ^ 2 + m.zz * z ^ 2 + m.xy * (x * y) + m.xz * (x * z) + m.yz * (y * z)
def eval (m : Q3) (x y z : ℝ) : ℝ := m.b + m.lin x y z + m.quad x y z
/-- the value on the ray to `(x, y, z)` -/
def ray (m : Q3) (x y z t : ℝ) : ℝ := m.b + m.lin x y z * t + m.quad x y z * t ^ 2
def l1 (m : Q3) : ℝ := |m.x| + |m.y| + |m.z|
def l2 (m : Q3) : ℝ := |m.xx| + |m.yy| + |m.zz| + |m.xy| + |m.xz| + |m.yz|
end Q3

theorem mul_box {c x : ℝ} (h : |x| ≤ 1) : |c * x| ≤ |c| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h
theorem abs3 (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
theorem mul_abs_le_one {x y : ℝ} (h : |x| ≤ 1) (h' : |y| ≤ 1) : |x * y| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ h (abs_nonneg _) h'

theorem lin_le {a b c x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) : |a * x + b * y + c * z| ≤ |a| + |b| + |c| :=
  (abs3 _ _ _).trans (add_le_add (add_le_add (mul_box hx) (mul_box hy)) (mul_box hz))

theorem quad_le {a b c d e f x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    |a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + d * (x * y) + e * (x * z) + f * (y * z)| ≤ |a| + |b| + |c| + |d| + |e| + |f| := by
  have h1 := abs3 (a * x ^ 2) (b * y ^ 2) (c * z ^ 2)
  have h2 := abs3 (a * x ^ 2 + b * y ^ 2 + c * z ^ 2) (d * (x * y)) (e * (x * z))
  have h3 := abs_add_le (a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + d * (x * y) + e * (x * z)) (f * (y * z))
  have s : ∀ {c t : ℝ}, |t| ≤ 1 → |c * t ^ 2| ≤ |c| := fun h => mul_box (by rw [sq]; exact mul_abs_le_one h h)
  linarith [s (c := a) hx, s (c := b) hy, s (c := c) hz, mul_box (c := d) (mul_abs_le_one hx hy), mul_box (c := e) (mul_abs_le_one hx hz),
    mul_box (c := f) (mul_abs_le_one hy hz)]

theorem Q3.bounds (m : Q3) {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) : |m.lin x y z| ≤ m.l1 ∧ |m.quad x y z| ≤ m.l2 :=
  ⟨lin_le hx hy hz, quad_le hx hy hz⟩

theorem Q3.near (m : Q3) {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) : |m.eval x y z - m.b| ≤ m.l1 + m.l2 := by
  obtain ⟨h1, h2⟩ := m.bounds hx hy hz
  rw [Q3.eval, show m.b + m.lin x y z + m.quad x y z - m.b = m.lin x y z + m.quad x y z by ring]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-! ### The third derivative along a ray -/

/-- `(r² + R² - q²) / 2 - r R (c cos Δ - s sin Δ)` along a ray, `r`, `R`, `q`, `Δ` polynomials of degree 2, `Δ 0 = 0`; `c`, `s` need not lie on the circle. -/
def HH (r0 r1 r2 R0 R1 R2 q0 q1 q2 h1 h2 c s t : ℝ) : ℝ :=
  ((r0 + r1 * t + r2 * t ^ 2) ^ 2 + (R0 + R1 * t + R2 * t ^ 2) ^ 2 - (q0 + q1 * t + q2 * t ^ 2) ^ 2) / 2 -
    (r0 + r1 * t + r2 * t ^ 2) * (R0 + R1 * t + R2 * t ^ 2) * (c * Real.cos (h1 * t + h2 * t ^ 2) - s * Real.sin (h1 * t + h2 * t ^ 2))

/-- products of bounds -/
theorem mul_leB {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

/-- the third derivative, term by term -/
theorem third_le {r r' R R' R'' q' q'' C S D E : ℝ} {rp Rp r1' R1' R2' Q1' Q2' H1' H2' sp : ℝ} (hr : |r| ≤ rp) (hr1 : |r'| ≤ r1') (hR : |R| ≤ Rp) (hR1 : |R'| ≤ R1')
    (hR2 : |R''| ≤ R2') (hq1 : |q'| ≤ Q1') (hq2 : |q''| ≤ Q2') (hC : |C| ≤ 1) (hS : |S| ≤ sp) (hD : |D| ≤ H1') (hE : |E| ≤ H2') :
    |3 * (R' * R'') - 3 * (q' * q'') - 3 * (r' * R'') * C + 3 * ((2 * (r' * R') + r * R'') * (D * S)) + 3 * ((r' * R + r * R') * (C * D ^ 2 + S * E)) +
      r * R * (D * (3 * (C * E) - S * D ^ 2))| ≤
    3 * (R1' * R2' + Q1' * Q2') + rp * Rp * H1' * (sp * H1' ^ 2 + 3 * H2') + 3 * (r1' * Rp + rp * R1') * (H1' ^ 2 + sp * H2') +
        3 * (2 * r1' * R1' + rp * R2') * (H1' * sp) + 3 * r1' * R2' := by
  have hD2 : |D ^ 2| ≤ H1' ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hD 2
  have t1 := mul_leB hR1 hR2
  have t2 := mul_leB hq1 hq2
  have t3 := mul_leB (mul_leB hr1 hR2) hC
  have a4 : |2 * (r' * R') + r * R''| ≤ 2 * (r1' * R1') + rp * R2' := by
    have := abs_add_le (2 * (r' * R')) (r * R'')
    rw [abs_mul 2, abs_two] at this
    linarith [mul_leB hr1 hR1, mul_leB hr hR2]
  have t4 := mul_leB a4 (mul_leB hD hS)
  have a5 : |r' * R + r * R'| ≤ r1' * Rp + rp * R1' := (abs_add_le _ _).trans (add_le_add (mul_leB hr1 hR) (mul_leB hr hR1))
  have b5 : |C * D ^ 2 + S * E| ≤ 1 * H1' ^ 2 + sp * H2' := (abs_add_le _ _).trans (add_le_add (mul_leB hC hD2) (mul_leB hS hE))
  have t5 := mul_leB a5 b5
  have b6 : |3 * (C * E) - S * D ^ 2| ≤ 3 * (1 * H2') + sp * H1' ^ 2 := by
    have := abs_sub (3 * (C * E)) (S * D ^ 2)
    rw [abs_mul 3, abs_of_pos (three_pos : (0 : ℝ) < 3)] at this
    linarith [mul_leB hC hE, mul_leB hS hD2]
  have t6 := mul_leB (mul_leB hr hR) (mul_leB hD b6)
  rw [abs_le] at t1 t2 t3 t4 t5 t6 ⊢
  constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2, t6.1, t6.2]

/-- the turned unit vector stays small -/
theorem turn_le {c s x : ℝ} (hcs : c ^ 2 + s ^ 2 ≤ 1) : |c * Real.cos x - s * Real.sin x| ≤ 1 ∧ |s * Real.cos x + c * Real.sin x| ≤ min 1 (|s| + |x|) := by
  have e := Real.sin_sq_add_cos_sq x
  have hc : |c| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg s])
  refine ⟨abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg (s * Real.cos x + c * Real.sin x)]), le_min (abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg (c * Real.cos x - s * Real.sin x)])) ?_⟩
  have h1 := mul_leB (le_refl |s|) (Real.abs_cos_le_one x)
  have h2 := mul_leB hc (Real.abs_sin_le_abs (x := x))
  linarith [abs_add_le (s * Real.cos x) (c * Real.sin x)]

/-- **The bound along a ray.** `r'`, …: bounds of `r`, `R` (index 0), of the first derivatives (1) and of half the second derivatives (2). -/
theorem HH_bound {r0 r1 R0 R1 R2 q0 q1 q2 h1 h2 c s : ℝ} {rp Rp r1' R1' R2' Q1' Q2' H1' H2' sp : ℝ}
    (hcs : c ^ 2 + s ^ 2 ≤ 1) (hr : |r0| + |r1| ≤ rp) (hR : |R0| + |R1| + |R2| ≤ Rp) (hr1 : |r1| ≤ r1') (hR1 : |R1| + 2 * |R2| ≤ R1') (hR2 : 2 * |R2| ≤ R2')
    (hq1 : |q1| + 2 * |q2| ≤ Q1') (hq2 : 2 * |q2| ≤ Q2') (hh1 : |h1| + 2 * |h2| ≤ H1') (hh2 : 2 * |h2| ≤ H2') (hs : min 1 (|s| + (|h1| + |h2|)) ≤ sp) :
    |HH r0 r1 0 R0 R1 R2 q0 q1 q2 h1 h2 c s 1| ≤ |(r0 ^ 2 + R0 ^ 2 - q0 ^ 2) / 2 - r0 * R0 * c| +
      |r0 * r1 + R0 * R1 - q0 * q1 - (r1 * R0 + r0 * R1) * c + r0 * R0 * s * h1| +
      |(r1 ^ 2 / 2) + (R1 ^ 2 / 2 + R0 * R2) - (q1 ^ 2 / 2 + q0 * q2) - (r1 * R1 + r0 * R2) * c + (r1 * R0 + r0 * R1) * s * h1 + r0 * R0 * (s * h2 + c * h1 ^ 2 / 2)| +
      (3 * (R1' * R2' + Q1' * Q2') + rp * Rp * H1' * (sp * H1' ^ 2 + 3 * H2') + 3 * (r1' * Rp + rp * R1') * (H1' ^ 2 + sp * H2') +
        3 * (2 * r1' * R1' + rp * R2') * (H1' * sp) + 3 * r1' * R2') / 6 := by
  have dp : ∀ a b d t : ℝ, HasDerivAt (fun t : ℝ => a + b * t + d * t ^ 2) (b + 2 * d * t) t := fun a b d t =>
    ((((hasDerivAt_id t).const_mul b).const_add a).add ((hasDerivAt_pow 2 t).const_mul d)).congr_deriv (by push_cast; ring)
  have dl : ∀ a b t : ℝ, HasDerivAt (fun t : ℝ => a + b * t) b t := fun a b t => (((hasDerivAt_id t).const_mul b).const_add a).congr_deriv (by ring)
  have dΔ : ∀ t : ℝ, HasDerivAt (fun t : ℝ => h1 * t + h2 * t ^ 2) (h1 + 2 * h2 * t) t := fun t =>
    (((hasDerivAt_id t).const_mul h1).add ((hasDerivAt_pow 2 t).const_mul h2)).congr_deriv (by push_cast; ring)
  set Δ : ℝ → ℝ := fun t => h1 * t + h2 * t ^ 2 with hΔ
  set C : ℝ → ℝ := fun t => c * Real.cos (Δ t) - s * Real.sin (Δ t) with hC
  set S : ℝ → ℝ := fun t => s * Real.cos (Δ t) + c * Real.sin (Δ t) with hS
  set r : ℝ → ℝ := fun t => r0 + r1 * t with hr'
  set R : ℝ → ℝ := fun t => R0 + R1 * t + R2 * t ^ 2 with hR'
  set q : ℝ → ℝ := fun t => q0 + q1 * t + q2 * t ^ 2 with hq'
  set D : ℝ → ℝ := fun t => h1 + 2 * h2 * t with hD'
  set Rd : ℝ → ℝ := fun t => R1 + 2 * R2 * t with hRd
  set qd : ℝ → ℝ := fun t => q1 + 2 * q2 * t with hqd
  have dC : ∀ t, HasDerivAt C (-(S t * D t)) t := fun t => (((dΔ t).cos.const_mul c).sub ((dΔ t).sin.const_mul s)).congr_deriv (by simp only [hS, hD']; ring)
  have dS : ∀ t, HasDerivAt S (C t * D t) t := fun t => (((dΔ t).cos.const_mul s).add ((dΔ t).sin.const_mul c)).congr_deriv (by simp only [hC, hD']; ring)
  have dr : ∀ t, HasDerivAt r r1 t := dl r0 r1
  have dR : ∀ t, HasDerivAt R (Rd t) t := dp R0 R1 R2
  have dq : ∀ t, HasDerivAt q (qd t) t := dp q0 q1 q2
  have dD : ∀ t, HasDerivAt D (2 * h2) t := dl h1 (2 * h2)
  have dRd : ∀ t, HasDerivAt Rd (2 * R2) t := dl R1 (2 * R2)
  have dqd : ∀ t, HasDerivAt qd (2 * q2) t := dl q1 (2 * q2)
  have key := ray_bound (h := fun t => (r t ^ 2 + R t ^ 2 - q t ^ 2) / 2 - r t * R t * C t)
    (h₁ := fun t => r t * r1 + R t * Rd t - q t * qd t - (r1 * R t + r t * Rd t) * C t + r t * R t * (S t * D t))
    (h₂ := fun t => r1 ^ 2 + (Rd t ^ 2 + R t * (2 * R2)) - (qd t ^ 2 + q t * (2 * q2)) - (2 * (r1 * Rd t) + r t * (2 * R2)) * C t +
      2 * ((r1 * R t + r t * Rd t) * (S t * D t)) + r t * R t * (C t * D t ^ 2 + S t * (2 * h2)))
    (h₃ := fun t => 3 * (Rd t * (2 * R2)) - 3 * (qd t * (2 * q2)) - 3 * (r1 * (2 * R2)) * C t + 3 * ((2 * (r1 * Rd t) + r t * (2 * R2)) * (D t * S t)) +
      3 * ((r1 * R t + r t * Rd t) * (C t * D t ^ 2 + S t * (2 * h2))) + r t * R t * (D t * (3 * (C t * (2 * h2)) - S t * D t ^ 2)))
    (C := 3 * (R1' * R2' + Q1' * Q2') + rp * Rp * H1' * (sp * H1' ^ 2 + 3 * H2') + 3 * (r1' * Rp + rp * R1') * (H1' ^ 2 + sp * H2') +
        3 * (2 * r1' * R1' + rp * R2') * (H1' * sp) + 3 * r1' * R2')
    (fun t _ => (((((dr t).pow 2).add ((dR t).pow 2)).sub ((dq t).pow 2)).div_const 2 |>.sub (((dr t).mul (dR t)).mul (dC t))).congr_deriv (by simp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Pi.sub_apply]; push_cast; ring))
    (fun t _ => (((((((dr t).mul_const r1).add ((dR t).mul (dRd t))).sub ((dq t).mul (dqd t))).sub ((((dR t).const_mul r1).add ((dr t).mul (dRd t))).mul (dC t))).add
      (((dr t).mul (dR t)).mul ((dS t).mul (dD t))))).congr_deriv (by simp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Pi.sub_apply]; ring))
    (fun t _ => (((((((((dRd t).pow 2).add ((dR t).mul_const (2 * R2))).const_add (r1 ^ 2)).sub (((dqd t).pow 2).add ((dq t).mul_const (2 * q2)))).sub
      ((((((dRd t).const_mul r1).const_mul 2).add ((dr t).mul_const (2 * R2)))).mul (dC t))).add
      ((((((dR t).const_mul r1).add ((dr t).mul (dRd t))).mul ((dS t).mul (dD t))).const_mul 2))).add
      (((dr t).mul (dR t)).mul (((dC t).mul ((dD t).pow 2)).add ((dS t).mul_const (2 * h2)))))).congr_deriv (by simp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Pi.sub_apply]; push_cast; ring))
    (fun t ht => by
      have lin1 : ∀ a b : ℝ, |a + b * t| ≤ |a| + |b| := fun a b => (abs_add_le _ _).trans (add_le_add le_rfl (mul_box (abs_le.2 ⟨by linarith [ht.1], ht.2⟩)))
      have t2 : |t ^ 2| ≤ 1 := by rw [abs_of_nonneg (sq_nonneg t)]; nlinarith [ht.1, ht.2]
      have two : ∀ a : ℝ, |2 * a| = 2 * |a| := fun a => by rw [abs_mul, abs_two]
      refine third_le ((lin1 _ _).trans hr) hr1 ?_ ((lin1 _ _).trans (by rw [two]; exact hR1)) (by rw [two]; exact hR2) ((lin1 _ _).trans (by rw [two]; exact hq1))
        (by rw [two]; exact hq2) (turn_le hcs).1 (((turn_le hcs).2.trans (min_le_min_left 1 (add_le_add le_rfl ?_))).trans hs) ((lin1 _ _).trans (by rw [two]; exact hh1)) (by rw [two]; exact hh2)
      · exact (abs_add_le _ _).trans ((add_le_add (lin1 _ _) (mul_box t2)).trans hR)
      · exact (abs_add_le _ _).trans (add_le_add (mul_box (abs_le.2 ⟨by linarith [ht.1], ht.2⟩)) (mul_box t2)))
  have e1 : HH r0 r1 0 R0 R1 R2 q0 q1 q2 h1 h2 c s 1 = (r 1 ^ 2 + R 1 ^ 2 - q 1 ^ 2) / 2 - r 1 * R 1 * C 1 := by simp only [HH, hr', hR', hq', hC, hΔ]; ring_nf
  rw [e1]
  refine key.trans (le_of_eq ?_)
  have c0 : C 0 = c := by simp [hC, hΔ]
  have s0 : S 0 = s := by simp [hS, hΔ]
  have r00 : r 0 = r0 := by simp [hr']
  have R00 : R 0 = R0 := by simp [hR']
  have q00 : q 0 = q0 := by simp [hq']
  have D0 : D 0 = h1 := by simp [hD']
  have Rd0 : Rd 0 = R1 := by simp [hRd]
  have qd0 : qd 0 = q1 := by simp [hqd]
  beta_reduce
  rw [c0, s0, r00, R00, q00, D0, Rd0, qd0]
  have half : ∀ a : ℝ, |a| / 2 = |a / 2| := fun a => by rw [abs_div, abs_two]
  rw [half]
  congr 1; congr 1
  · congr 2; ring
  · congr 1; ring

/-! ### The criterion -/

/-- a quadratic model that does not depend on the distance -/
structure Q2 where
  (b x y xx yy xy : ℝ)

namespace Q2
def lin (m : Q2) (x y : ℝ) : ℝ := m.x * x + m.y * y
def quad (m : Q2) (x y : ℝ) : ℝ := m.xx * x ^ 2 + m.yy * y ^ 2 + m.xy * (x * y)
def eval (m : Q2) (x y : ℝ) : ℝ := m.b + m.lin x y + m.quad x y
def l1 (m : Q2) : ℝ := |m.x| + |m.y|
def l2 (m : Q2) : ℝ := |m.xx| + |m.yy| + |m.xy|
theorem bounds (m : Q2) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |m.lin x y| ≤ m.l1 ∧ |m.quad x y| ≤ m.l2 := by
  refine ⟨(abs_add_le _ _).trans (add_le_add (mul_box hx) (mul_box hy)), (abs3 _ _ _).trans ?_⟩
  have s : ∀ {t : ℝ}, |t| ≤ 1 → |t ^ 2| ≤ 1 := fun h => by rw [sq]; exact mul_abs_le_one h h
  exact add_le_add (add_le_add (mul_box (s hx)) (mul_box (s hy))) (mul_box (mul_abs_le_one hx hy))
end Q2

/-- The Taylor coefficients of `(r² + R² - q²) / 2 - r R cos h` at the center of the box, `r = r₀ + ρ z`; `0` for exact coefficients of `h`. -/
def resid (R q : Q2) (h : Q3) (r₀ ρ c s : ℝ) : Q3 where
  b := (r₀ ^ 2 + R.b ^ 2 - q.b ^ 2) / 2 - r₀ * R.b * c
  x := (R.b - r₀ * c) * R.x - q.b * q.x + r₀ * R.b * s * h.x
  y := (R.b - r₀ * c) * R.y - q.b * q.y + r₀ * R.b * s * h.y
  z := ρ * (r₀ - R.b * c) + r₀ * R.b * s * h.z
  xx := (R.x ^ 2 - q.x ^ 2) / 2 + (R.b - r₀ * c) * R.xx - q.b * q.xx + r₀ * s * R.x * h.x + r₀ * R.b * (s * h.xx + c * h.x ^ 2 / 2)
  yy := (R.y ^ 2 - q.y ^ 2) / 2 + (R.b - r₀ * c) * R.yy - q.b * q.yy + r₀ * s * R.y * h.y + r₀ * R.b * (s * h.yy + c * h.y ^ 2 / 2)
  zz := ρ ^ 2 / 2 + ρ * R.b * s * h.z + r₀ * R.b * (s * h.zz + c * h.z ^ 2 / 2)
  xy := R.x * R.y - q.x * q.y + (R.b - r₀ * c) * R.xy - q.b * q.xy + r₀ * s * (R.x * h.y + R.y * h.x) + r₀ * R.b * (s * h.xy + c * (h.x * h.y))
  xz := ρ * (R.b * s * h.x - R.x * c) + r₀ * s * R.x * h.z + r₀ * R.b * (s * h.xz + c * (h.x * h.z))
  yz := ρ * (R.b * s * h.y - R.y * c) + r₀ * s * R.y * h.z + r₀ * R.b * (s * h.yz + c * (h.y * h.z))

/-- The bound of the third derivative. `B₁ B₂`, `K₁ K₂`, `A₁ A₂`: sums of the absolute values of the linear and of the quadratic coefficients of `R`, `q`, `h`;
`P = r⁺ R⁺`. -/
def third (rp ρ Rp B₁ B₂ K₁ K₂ A₁ A₂ sp : ℝ) : ℝ :=
  3 * ((B₁ + 2 * B₂) * (2 * B₂) + (K₁ + 2 * K₂) * (2 * K₂)) + rp * Rp * (A₁ + 2 * A₂) * (sp * (A₁ + 2 * A₂) ^ 2 + 3 * (2 * A₂)) +
    3 * (ρ * Rp + rp * (B₁ + 2 * B₂)) * ((A₁ + 2 * A₂) ^ 2 + sp * (2 * A₂)) + 3 * (2 * ρ * (B₁ + 2 * B₂) + rp * (2 * B₂)) * ((A₁ + 2 * A₂) * sp) +
    3 * ρ * (2 * B₂)

theorem turn_move {c s x sp : ℝ} (hcs : c ^ 2 + s ^ 2 ≤ 1) (hs : min 1 (|s| + |x|) ≤ sp) : |c * Real.cos x - s * Real.sin x - c| ≤ |x| * sp := by
  have key := ray_step (f := fun t => c * Real.cos (x * t) - s * Real.sin (x * t) - c) (f' := fun t => -(x * (s * Real.cos (x * t) + c * Real.sin (x * t))))
    (C := |x| * sp) 0 (by simp) (fun t _ => by
      have d : HasDerivAt (fun t : ℝ => x * t) x t := ((hasDerivAt_id t).const_mul x).congr_deriv (by ring)
      exact (((d.cos.const_mul c).sub (d.sin.const_mul s)).sub_const c).congr_deriv (by ring)) (fun t ht => by
      rw [abs_neg, pow_zero, mul_one]
      refine mul_leB le_rfl ((turn_le hcs).2.trans ((min_le_min_left 1 (add_le_add le_rfl (mul_box ?_))).trans hs))
      exact abs_le.2 ⟨by linarith [ht.1], ht.2⟩) 1 ⟨zero_le_one, le_rfl⟩
  simpa using key

/-- The value of the model in the equation of the end, for the modeled `R` and `q`. -/
theorem model_value {R q : Q2} {h : Q3} {r₀ ρ c s B₁ B₂ K₁ K₂ A₁ A₂ sp x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) (hr : 0 ≤ r₀) (hρ : 0 ≤ ρ) (hR : 0 ≤ R.b)
    (hcs : c ^ 2 + s ^ 2 ≤ 1) (b1 : R.l1 ≤ B₁) (b2 : R.l2 ≤ B₂) (k1 : q.l1 ≤ K₁) (k2 : q.l2 ≤ K₂) (a1 : h.l1 ≤ A₁) (a2 : h.l2 ≤ A₂) (hs : min 1 (|s| + (A₁ + A₂)) ≤ sp) :
    |((r₀ + ρ * z) ^ 2 + R.eval x y ^ 2 - q.eval x y ^ 2) / 2 -
        (r₀ + ρ * z) * R.eval x y * (c * Real.cos (h.lin x y z + h.quad x y z) - s * Real.sin (h.lin x y z + h.quad x y z))| ≤
      |(resid R q h r₀ ρ c s).b| + (resid R q h r₀ ρ c s).l1 + (resid R q h r₀ ρ c s).l2 + third (r₀ + ρ) ρ (R.b + B₁ + B₂) B₁ B₂ K₁ K₂ A₁ A₂ sp / 6 := by
  obtain ⟨r1, r2⟩ := R.bounds hx hy
  obtain ⟨q1, q2⟩ := q.bounds hx hy
  obtain ⟨h1, h2⟩ := h.bounds hx hy hz
  have z1 : |ρ * z| ≤ ρ := (mul_box hz).trans_eq (abs_of_nonneg hρ)
  have key := HH_bound (r0 := r₀) (r1 := ρ * z) (R0 := R.b) (R1 := R.lin x y) (R2 := R.quad x y) (q0 := q.b) (q1 := q.lin x y) (q2 := q.quad x y) (h1 := h.lin x y z)
    (h2 := h.quad x y z) (c := c) (s := s) (rp := r₀ + ρ) (Rp := R.b + B₁ + B₂) (r1' := ρ) (R1' := B₁ + 2 * B₂) (R2' := 2 * B₂) (Q1' := K₁ + 2 * K₂) (Q2' := 2 * K₂)
    (H1' := A₁ + 2 * A₂) (H2' := 2 * A₂) (sp := sp) hcs (by rw [abs_of_nonneg hr]; linarith) (by rw [abs_of_nonneg hR]; linarith) z1 (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) ((min_le_min_left 1 (by linarith)).trans hs)
  have e : HH r₀ (ρ * z) 0 R.b (R.lin x y) (R.quad x y) q.b (q.lin x y) (q.quad x y) (h.lin x y z) (h.quad x y z) c s 1 =
      ((r₀ + ρ * z) ^ 2 + R.eval x y ^ 2 - q.eval x y ^ 2) / 2 -
        (r₀ + ρ * z) * R.eval x y * (c * Real.cos (h.lin x y z + h.quad x y z) - s * Real.sin (h.lin x y z + h.quad x y z)) := by
    simp only [HH, Q2.eval, mul_one, one_pow, zero_mul, add_zero]
  rw [e] at key
  refine key.trans (add_le_add (add_le_add (add_le_add le_rfl ?_) ?_) (le_of_eq ?_))
  · refine le_trans (le_of_eq ?_) ((resid R q h r₀ ρ c s).bounds hx hy hz).1
    congr 1; simp only [resid, Q3.lin, Q2.lin]; ring
  · refine le_trans (le_of_eq ?_) ((resid R q h r₀ ρ c s).bounds hx hy hz).2
    congr 1; simp only [resid, Q3.lin, Q2.lin, Q3.quad, Q2.quad]; ring
  · simp only [third]

/-- The changes from the modeled to the true `R`, `q` and cosine. `W` bounds `r`, `V` bounds the true `R`. -/
theorem change_le {r R R' q q' C co c w εR εq κ τ W V Q X S : ℝ} (hR : |R' - R| ≤ εR) (hq : |q' - q| ≤ εq) (hC : |co - C| ≤ τ) (hc : |C - c| ≤ w) (hr : |r| ≤ W) (hV : |R'| ≤ V)
    (hX : |(R' + R) / 2 - r * c| ≤ X) (hκ : X + W * w ≤ κ) (hQ : |(q' + q) / 2| ≤ Q) (hS : |(r ^ 2 + R ^ 2 - q ^ 2) / 2 - r * R * C| ≤ S) :
    |r ^ 2 + R' ^ 2 - 2 * r * R' * co - q' ^ 2| ≤ 2 * (S + εR * κ + εq * Q + W * V * τ) := by
  have t0 : |(R' + R) / 2 - r * C| ≤ κ := by
    have e : (R' + R) / 2 - r * C = ((R' + R) / 2 - r * c) - r * (C - c) := by ring
    rw [e]; exact (abs_sub _ _).trans ((add_le_add hX (mul_leB hr hc)).trans hκ)
  have t1 := mul_leB hR t0
  have t2 := mul_leB hq hQ
  have t3 := mul_leB (mul_leB hr hV) hC
  have e : r ^ 2 + R' ^ 2 - 2 * r * R' * co - q' ^ 2 = 2 * (((r ^ 2 + R ^ 2 - q ^ 2) / 2 - r * R * C) +
      (R' - R) * ((R' + R) / 2 - r * C) - (q' - q) * ((q' + q) / 2) - r * R' * (co - C)) := by ring
  rw [e, abs_mul, abs_two]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  rw [abs_le] at hS t1 t2 t3 ⊢
  constructor <;> linarith [hS.1, hS.2, t1.1, t1.2, t2.1, t2.2, t3.1, t3.2]

/-- the same angle addition with rounded cosine and sine -/
theorem cos_round {a Δ c s τ : ℝ} (hτ : |c - Real.cos a| + |s - Real.sin a| ≤ τ) : |Real.cos (a + Δ) - (c * Real.cos Δ - s * Real.sin Δ)| ≤ τ := by
  rw [Real.cos_add]
  have : Real.cos a * Real.cos Δ - Real.sin a * Real.sin Δ - (c * Real.cos Δ - s * Real.sin Δ) = -((c - Real.cos a) * Real.cos Δ) + (s - Real.sin a) * Real.sin Δ := by ring
  rw [this]
  refine (abs_add_le _ _).trans ((add_le_add ?_ ?_).trans hτ)
  · rw [abs_neg]; exact mul_box (Real.abs_cos_le_one Δ)
  · exact mul_box (Real.abs_sin_le_one Δ)

/-- Room around the center: the sine is at least `s - τ - w` within `w` of `a`, and the interval lies in `(0, π)`. -/
theorem sin_room {a s τ w : ℝ} (ha : 0 ≤ a) (ha' : a ≤ Real.pi) (hτ : |s - Real.sin a| ≤ τ) (hw : τ + w < s) :
    (∀ t, |t - a| ≤ w → s - τ - w ≤ Real.sin t) ∧ 0 < a - w ∧ a + w < Real.pi := by
  have h := abs_le.1 hτ
  have up : Real.sin a ≤ a := Real.sin_le ha
  have up' : Real.sin a ≤ Real.pi - a := by rw [← Real.sin_pi_sub]; exact Real.sin_le (by linarith)
  refine ⟨fun t ht => ?_, by linarith, by linarith⟩
  have := abs_le.1 ((Real.abs_sin_sub_sin_le t a).trans ht)
  linarith

/-- `hw_model` with the arithmetic of the coefficients done -/
theorem hw_near {r r₀ ρ R R' q q' c s C h₀ Δ m τ εR εq U Qp V Rm w κ γ δ S : ℝ} (rl : r₀ - ρ ≤ r) (ru : r ≤ r₀ + ρ) (hr : 0 < r₀ - ρ) (Rl : Rm ≤ R') (Ru : R' ≤ V) (hRm : 0 < Rm)
    (hC : C = c * Real.cos Δ - s * Real.sin Δ) (hm : m = h₀ + Δ) (hτ : |c - Real.cos h₀| + |s - Real.sin h₀| ≤ τ) (hh : 0 ≤ h₀) (hh' : h₀ ≤ Real.pi) (hδ : 0 ≤ δ)
    (hΔ : |Δ| ≤ w) (hpos : τ + (w + δ) < s) (hγ : γ ≤ (r₀ - ρ) * Rm * (s - τ - (w + δ))) (hR : |R' - R| ≤ εR) (hq : |q' - q| ≤ εq) (hc : |C - c| ≤ U)
    (hX : |(R' + R) / 2 - r * c| ≤ κ) (hQ : |(q' + q) / 2| ≤ Qp) (hS : |(r ^ 2 + R ^ 2 - q ^ 2) / 2 - r * R * C| ≤ S)
    (hE : S + εR * (κ + (r₀ + ρ) * U) + εq * Qp + (r₀ + ρ) * V * τ ≤ γ * δ) :
    |Disks.hw (q' ^ 2) R' r - m| ≤ δ ∧ 0 < m - δ ∧ m + δ < Real.pi := by
  obtain ⟨hsin, p1, p2⟩ := sin_room hh hh' (by linarith [abs_nonneg (c - Real.cos h₀)]) hpos
  have hΔ' := abs_le.1 hΔ
  have pos1 : 0 < m - δ := by linarith
  have pos2 : m + δ < Real.pi := by linarith
  have rpos : 0 < r := hr.trans_le rl
  have Rpos : 0 < R' := hRm.trans_le Rl
  refine ⟨(end_near (φ := 0) (γ := 2 * γ) rpos Rpos hδ pos1.le pos2.le ?_ ?_).1, pos1, pos2⟩
  · have a1 : |r| ≤ r₀ + ρ := by rw [abs_of_pos rpos]; exact ru
    have a2 : |R'| ≤ V := by rw [abs_of_pos Rpos]; exact Ru
    have a3 : |Real.cos m - C| ≤ τ := by rw [hm, hC]; exact cos_round hτ
    have k := change_le hR hq a3 hc a1 a2 hX le_rfl hQ hS
    refine k.trans ?_
    rw [mul_assoc 2 γ δ]
    exact mul_le_mul_of_nonneg_left hE zero_le_two
  · intro t ht
    have st := hsin t (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2])
    have p : (r₀ - ρ) * Rm * (s - τ - (w + δ)) ≤ r * R' * Real.sin t :=
      mul_le_mul (mul_le_mul rl Rl hRm.le rpos.le) st (by linarith) (mul_pos rpos Rpos).le
    linarith

/-- **The criterion for `del`** (`check/crit2.py`). `R = R̂ ± εR` and `q = q̂ ± εq` (tables per disk and box), `|c - cos h₀| + |s - sin h₀| ≤ τ`; all other numbers are rational. One application serves both ends `φ ± h`, in full bands and in bands cut by the hexagon. -/
theorem hw_model {R q : Q2} {h : Q3} {r₀ ρ c s τ εR εq B₁ B₂ K₁ K₂ A₁ A₂ sp γ δ : ℝ} (hρ : 0 ≤ ρ) (hr : ρ < r₀) (hR : εR + B₁ + B₂ < R.b) (hq : 0 ≤ q.b) (hεR : 0 ≤ εR)
    (hcs : c ^ 2 + s ^ 2 ≤ 1) (hs0 : 0 ≤ s) (hτ : |c - Real.cos h.b| + |s - Real.sin h.b| ≤ τ) (hh : 0 ≤ h.b) (hh' : h.b ≤ Real.pi) (hδ : 0 ≤ δ)
    (b1 : R.l1 ≤ B₁) (b2 : R.l2 ≤ B₂) (k1 : q.l1 ≤ K₁) (k2 : q.l2 ≤ K₂) (a1 : h.l1 ≤ A₁) (a2 : h.l2 ≤ A₂) (hs : min 1 (s + (A₁ + A₂)) ≤ sp)
    (hpos : τ + A₁ + A₂ + δ < s) (hγ : γ ≤ (r₀ - ρ) * (R.b - B₁ - B₂ - εR) * (s - τ - A₁ - A₂ - δ))
    (hE : |(resid R q h r₀ ρ c s).b| + (resid R q h r₀ ρ c s).l1 + (resid R q h r₀ ρ c s).l2 + third (r₀ + ρ) ρ (R.b + B₁ + B₂) B₁ B₂ K₁ K₂ A₁ A₂ sp / 6 +
      εR * (|R.b - r₀ * c| + B₁ + B₂ + εR + ρ + (r₀ + ρ) * ((A₁ + A₂) * sp)) + εq * (q.b + K₁ + K₂ + εq) + (r₀ + ρ) * (R.b + B₁ + B₂ + εR) * τ ≤ γ * δ)
    {x y z R' q' : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) (hR' : |R' - R.eval x y| ≤ εR) (hq' : |q' - q.eval x y| ≤ εq) :
    |Disks.hw (q' ^ 2) R' (r₀ + ρ * z) - h.eval x y z| ≤ δ ∧ 0 < h.eval x y z - δ ∧ h.eval x y z + δ < Real.pi := by
  obtain ⟨r1, r2⟩ := R.bounds hx hy
  obtain ⟨q1, q2⟩ := q.bounds hx hy
  obtain ⟨h1, h2⟩ := h.bounds hx hy hz
  have hΔ : |h.lin x y z + h.quad x y z| ≤ A₁ + A₂ := (abs_add_le _ _).trans (add_le_add (h1.trans a1) (h2.trans a2))
  have hs' : min 1 (|s| + (A₁ + A₂)) ≤ sp := by rwa [abs_of_nonneg hs0]
  have B1 : 0 ≤ B₁ := (abs_nonneg _).trans (r1.trans b1)
  have B2 : 0 ≤ B₂ := (abs_nonneg _).trans (r2.trans b2)
  have val := model_value (c := c) (s := s) hx hy hz (hρ.trans hr.le) hρ (by linarith only [B1, B2, hR, hεR]) hcs b1 b2 k1 k2 a1 a2 hs'
  have spos : 0 ≤ sp := (le_min zero_le_one ((abs_nonneg _).trans (hΔ.trans (le_add_of_nonneg_left hs0)))).trans hs
  have cc := (turn_move (c := c) (s := s) hcs ((min_le_min_left 1 (add_le_add le_rfl hΔ)).trans hs')).trans (mul_le_mul_of_nonneg_right hΔ spos)
  have c1 : |c| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith only [sq_nonneg s, hcs])
  have z1 : |ρ * z| ≤ ρ := (mul_box hz).trans_eq (abs_of_nonneg hρ)
  have hr' := abs_le.1 z1
  have er := abs_le.1 (r1.trans b1)
  have er2 := abs_le.1 (r2.trans b2)
  have eq1 := abs_le.1 (q1.trans k1)
  have eq2 := abs_le.1 (q2.trans k2)
  have hR1 := abs_le.1 hR'
  have hq1 := abs_le.1 hq'
  have eR : R.eval x y = R.b + R.lin x y + R.quad x y := rfl
  have eq : q.eval x y = q.b + q.lin x y + q.quad x y := rfl
  have X : |(R' + R.eval x y) / 2 - (r₀ + ρ * z) * c| ≤ |R.b - r₀ * c| + B₁ + B₂ + εR + ρ := by
    have e : (R' + R.eval x y) / 2 - (r₀ + ρ * z) * c = (R.b - r₀ * c) + (R' - R.eval x y) / 2 + (R.lin x y + R.quad x y) - ρ * z * c := by rw [eR]; ring
    have a' := abs_le.1 (mul_leB z1 c1)
    have d := abs_le.1 (le_refl |R.b - r₀ * c|)
    rw [e, abs_le]; constructor <;> linarith only [a'.1, a'.2, d.1, d.2, hR1.1, hR1.2, er.1, er.2, er2.1, er2.2, hεR]
  exact hw_near (Rm := R.b - B₁ - B₂ - εR) (V := R.b + B₁ + B₂ + εR) (Qp := q.b + K₁ + K₂ + εq) (w := A₁ + A₂) (by linarith only [hr'.1]) (by linarith only [hr'.2]) (by linarith only [hr])
    (by linarith only [eR, hR1.1, er.1, er2.1]) (by linarith only [eR, hR1.2, er.2, er2.2]) (by linarith only [hR]) rfl (by rw [Q3.eval]; ring) hτ hh hh' hδ hΔ (by linarith only [hpos])
    (hγ.trans_eq (by ring)) hR' hq' cc X (by rw [abs_le]; constructor <;> linarith only [eq, hq1.1, hq1.2, eq1.1, eq1.2, eq2.1, eq2.2, hq]) val hE

end SigmaFifteen.Model
