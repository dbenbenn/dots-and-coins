import Solutions.Sigma15.NumTan
import Solutions.Sigma15.NumGood
/-!
# The integer checker: means of `(√t - d)₊` for a tangent arc
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs Rule

/-- the part of the half width `√t` after the distance `d` from the center -/
def fT (d t : ℝ) : ℝ := pp (√t - d)
/-- `(T - d)₊² (2 T + d)` -/
def rT (d T : ℝ) : ℝ := pp (T - d) ^ 2 * (2 * T + d)
/-- its primitive -/
def gT' (d t : ℝ) : ℝ := rT d √t / 3

theorem fT_nonneg (d t : ℝ) : 0 ≤ fT d t := pp_nonneg _
theorem fT_mono (d : ℝ) {s t : ℝ} (h : s ≤ t) : fT d s ≤ fT d t := pp_mono (by linarith [Real.sqrt_le_sqrt h])
theorem fT_cont (d : ℝ) : Continuous (fT d) := continuous_pp.comp (by fun_prop)

/-- `gT'` lies above its tangents -/
theorem gT_lo {d : ℝ} (hd : 0 ≤ d) (a b : ℝ) : fT d a * (b - a) ≤ gT' d b - gT' d a := by
  unfold fT gT' rT
  have hS := Real.sqrt_nonneg b
  have hA := Real.sqrt_nonneg a
  have hb : b ≤ √b ^ 2 := by
    rcases le_total 0 b with h | h
    · rw [Real.sq_sqrt h]
    · exact h.trans (sq_nonneg _)
  rcases le_total a 0 with ha | ha
  · rw [Real.sqrt_eq_zero_of_nonpos ha, pp_of_nonpos (by linarith)]
    have := pp_nonneg (√b - d)
    have : 0 ≤ pp (√b - d) ^ 2 * (2 * √b + d) := by positivity
    linarith
  · have ha := Real.sq_sqrt ha
    generalize √b = S at *
    generalize √a = A at *
    rcases le_total A d with h | h
    · rw [pp_of_nonpos (by linarith : A - d ≤ 0)]
      have := pp_nonneg (S - d)
      have : 0 ≤ pp (S - d) ^ 2 * (2 * S + d) := by positivity
      linarith
    · rw [pp_of_nonneg (by linarith : 0 ≤ A - d)]
      have h1 : (A - d) * (b - a) ≤ (A - d) * (S ^ 2 - A ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      refine h1.trans ?_
      rcases le_total S d with h' | h'
      · rw [pp_of_nonpos (by linarith : S - d ≤ 0)]
        have h2 : S ^ 2 ≤ d ^ 2 := by nlinarith
        have h3 : 0 ≤ (A - d) * (A ^ 2 + A * d + d ^ 2 - 3 * S ^ 2) := mul_nonneg (by linarith) (by nlinarith)
        nlinarith
      · rw [pp_of_nonneg (by linarith : 0 ≤ S - d)]
        have h3 : 0 ≤ (S - A) ^ 2 * (2 * S + A) := by positivity
        nlinarith
theorem gT_hi {d : ℝ} (hd : 0 ≤ d) (a b : ℝ) : gT' d b - gT' d a ≤ fT d b * (b - a) := by have := gT_lo hd b a; linarith
theorem gT_deriv {d : ℝ} (hd : 0 ≤ d) (a : ℝ) : HasDerivAt (gT' d) (fT d a) a := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have h := Metric.continuousAt_iff.1 ((fT_cont d).continuousAt (x := a)) c hc
  obtain ⟨δ, h0, h⟩ := h
  filter_upwards [Metric.ball_mem_nhds a h0] with b hb
  have h1 := h hb
  rw [Real.dist_eq] at h1
  have h2 := gT_lo hd a b; have h3 := gT_hi hd a b
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul]
  have h4 : |gT' d b - gT' d a - (b - a) * fT d a| ≤ |(fT d b - fT d a) * (b - a)| := by
    rw [abs_of_nonneg (by linarith)]; exact le_trans (by linarith) (le_abs_self _)
  refine h4.trans ?_
  rw [abs_mul]; exact mul_le_mul_of_nonneg_right h1.le (abs_nonneg _)

/-- the mean of `fT d (S + P u)`, `u` uniform in `[-1, 1]` -/
def mT (d P S : ℝ) : ℝ := (gT' d (S + P) - gT' d (S - P)) / (2 * P)
theorem mean_u1 {d P : ℝ} (hd : 0 ≤ d) (hP : 0 < P) (S : ℝ) : ∫ x, fT d (S + P * x) ∂u1 = mT d P S := by
  have hc : Continuous fun x : ℝ => fT d (S + P * x) := (fT_cont d).comp (by fun_prop)
  rw [integral_u1, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => gT' d (S + P * x) / P) (f' := fun x => fT d (S + P * x)) (fun x _ => ?_) (hc.intervalIntegrable _ _)]
  · rw [mT, show S + P * 1 = S + P by ring, show S + P * -1 = S - P by ring]; field_simp
  · have h1 : HasDerivAt (fun x : ℝ => S + P * x) P x := by simpa using ((hasDerivAt_id x).const_mul P).const_add S
    have h2 := ((gT_deriv hd (S + P * x)).comp x h1).div_const P
    rwa [mul_div_cancel_right₀ _ hP.ne'] at h2

/-- a coordinate is uniform -/
theorem coord_int {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {φ : Ω → ℝ × ℝ} (hφ : MeasurePreserving φ μ U) {u : ℝ → ℝ → ℝ} (hu : IsCoord u) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ ω, f (u (φ ω).1 (φ ω).2) ∂μ = ∫ x, f x ∂u1 := by
  have push : ∀ g : ℝ × ℝ → ℝ, Continuous g → ∫ ω, g (φ ω) ∂μ = ∫ y, g y ∂U := fun g hg => by
    rw [← hφ.map_eq, integral_map hφ.measurable.aemeasurable hg.aestronglyMeasurable]
  have h1 : ∀ g : ℝ → ℝ, ∫ y : ℝ × ℝ, g y.1 ∂U = ∫ x, g x ∂u1 := fun g => by unfold U; rw [integral_fun_fst]; simp
  have h2 : ∀ g : ℝ → ℝ, ∫ y : ℝ × ℝ, g y.2 ∂U = ∫ x, g x ∂u1 := fun g => by unfold U; rw [integral_fun_snd]; simp
  have h3 : ∫ x, f (-x) ∂u1 = ∫ x, f x ∂u1 := by
    rw [integral_u1, integral_u1, intervalIntegral.integral_comp_neg]; norm_num
  rcases hu with rfl | rfl | rfl | rfl
  · rw [push (fun y => f y.1) (by fun_prop), h1]
  · rw [push (fun y => f (-y.1)) (by fun_prop), h1 fun x => f (-x), h3]
  · rw [push (fun y => f y.2) (by fun_prop), h2]
  · rw [push (fun y => f (-y.2)) (by fun_prop), h2 fun x => f (-x), h3]

/-- an error `e` of `t` -/
theorem mT_err {d P e S X Y : ℝ} (hd : 0 ≤ d) (hP : 0 < P) (he : 0 ≤ e) (h1 : fT d (S + P + e) ≤ X) (h2 : Y ≤ fT d (S - P - e)) :
    mT d P (S + e) ≤ mT d P S + e * (X - Y) / (2 * P) ∧ mT d P S - e * (X - Y) / (2 * P) ≤ mT d P (S - e) := by
  have m1 := fT_mono d (by linarith : S - P - e ≤ S - P)
  have m2 := fT_mono d (by linarith : S + P ≤ S + P + e)
  unfold mT
  rw [← add_div, ← sub_div]
  constructor <;> refine div_le_div_of_nonneg_right ?_ (by linarith)
  · have a1 := gT_hi hd (S + P) (S + P + e)
    have a2 := gT_lo hd (S - P) (S - P + e)
    have a3 := mul_le_mul_of_nonneg_left h1 he
    have a4 := mul_le_mul_of_nonneg_left (h2.trans m1) he
    rw [show S + e + P = S + P + e by ring, show S + e - P = S - P + e by ring]
    linarith
  · have a1 := gT_hi hd (S + P - e) (S + P)
    have a2 := gT_lo hd (S - P - e) (S - P)
    have a3 := mul_le_mul_of_nonneg_left (m2.trans h1) he
    have a4 := mul_le_mul_of_nonneg_left h2 he
    rw [show S - e + P = S + P - e by ring, show S - e - P = S - P - e by ring]
    linarith

theorem gT_chord {d : ℝ} (hd : 0 ≤ d) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {x y D v : ℝ} (hv : |y - x| = 2 * v) (hD : |fT d y - fT d x| ≤ D) :
    0 ≤ (1 - p) * gT' d x + p * gT' d y - gT' d ((1 - p) * x + p * y) ∧ (1 - p) * gT' d x + p * gT' d y - gT' d ((1 - p) * x + p * y) ≤ v * D / 2 := by
  obtain ⟨p0, p1⟩ := hp
  have q0 : 0 ≤ 1 - p := by linarith
  set w := (1 - p) * x + p * y with hw
  have pq : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  constructor
  · have a1 := mul_le_mul_of_nonneg_left (gT_lo hd w x) q0
    have a2 := mul_le_mul_of_nonneg_left (gT_lo hd w y) p0
    have a3 : (1 - p) * (fT d w * (x - w)) + p * (fT d w * (y - w)) = 0 := by rw [hw]; ring
    linarith
  · have a1 := mul_le_mul_of_nonneg_left (gT_lo hd x w) q0
    have a2 := mul_le_mul_of_nonneg_left (gT_lo hd y w) p0
    have a3 : (1 - p) * (fT d x * (w - x)) + p * (fT d y * (w - y)) = -(p * (1 - p) * ((fT d y - fT d x) * (y - x))) := by rw [hw]; ring
    have a4 : (fT d y - fT d x) * (y - x) ≤ D * (2 * v) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, hv]; exact mul_le_mul_of_nonneg_right hD (hv ▸ abs_nonneg _)
    have a5 : 0 ≤ D * (2 * v) := mul_nonneg ((abs_nonneg _).trans hD) (hv ▸ abs_nonneg _)
    have a6 := mul_le_mul_of_nonneg_left a4 (mul_nonneg p0 q0)
    have a7 := mul_le_mul_of_nonneg_right pq a5
    linarith
/-- the chord in the distance -/
theorem mT_chord {d P : ℝ} (hd : 0 ≤ d) (hP : 0 < P) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {x y D v : ℝ} (hv : |y - x| = 2 * v)
    (h1 : |fT d (y + P) - fT d (x + P)| ≤ D) (h2 : |fT d (y - P) - fT d (x - P)| ≤ D) :
    |(1 - p) * mT d P x + p * mT d P y - mT d P ((1 - p) * x + p * y)| ≤ v * D / (4 * P) := by
  have a1 := gT_chord hd hp (x := x + P) (y := y + P) (v := v) (by rw [← hv]; congr 1; ring) h1
  have a2 := gT_chord hd hp (x := x - P) (y := y - P) (v := v) (by rw [← hv]; congr 1; ring) h2
  rw [show (1 - p) * (x + P) + p * (y + P) = (1 - p) * x + p * y + P by ring] at a1
  rw [show (1 - p) * (x - P) + p * (y - P) = (1 - p) * x + p * y - P by ring] at a2
  have e : (1 - p) * mT d P x + p * mT d P y - mT d P ((1 - p) * x + p * y) = (((1 - p) * gT' d (x + P) + p * gT' d (y + P) - gT' d ((1 - p) * x + p * y + P)) -
      ((1 - p) * gT' d (x - P) + p * gT' d (y - P) - gT' d ((1 - p) * x + p * y - P))) / (2 * P) := by unfold mT; ring
  rw [e, abs_div, abs_of_pos (by linarith : 0 < 2 * P), show v * D / (4 * P) = v * D / 2 / (2 * P) by field_simp; ring]
  refine div_le_div_of_nonneg_right ?_ (by linarith)
  rw [abs_le]; constructor <;> linarith

/-! ### Rounded roots -/
theorem rT_nonneg {d T : ℝ} (hd : 0 ≤ d) (hT : 0 ≤ T) : 0 ≤ rT d T := by have := pp_nonneg (T - d); unfold rT; positivity
theorem rT_step {d T T' : ℝ} (hd : 0 ≤ d) (hT : 0 ≤ T) (h : T ≤ T') : 0 ≤ rT d T' - rT d T ∧ rT d T' - rT d T ≤ 6 * T' * pp (T' - d) * (T' - T) := by
  unfold rT
  have m := pp_mono (by linarith : T - d ≤ T' - d)
  have n := pp_nonneg (T - d)
  constructor
  · have h1 : pp (T - d) ^ 2 ≤ pp (T' - d) ^ 2 := pow_le_pow_left₀ n m 2
    have h2 := mul_le_mul h1 (by linarith : 2 * T + d ≤ 2 * T' + d) (by linarith) (sq_nonneg _)
    linarith
  · rcases le_total T' d with h1 | h1
    · rw [pp_of_nonpos (by linarith : T' - d ≤ 0), pp_of_nonpos (by linarith : T - d ≤ 0)]; simp
    · rw [pp_of_nonneg (by linarith : 0 ≤ T' - d)]
      rcases le_total T d with h2 | h2
      · rw [pp_of_nonpos (by linarith : T - d ≤ 0)]
        have h3 : (T' - d) * (2 * T' + d) ≤ (T' - T) * (6 * T') := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
        have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ T' - d)
        linarith
      · rw [pp_of_nonneg (by linarith : 0 ≤ T - d)]
        have h3 : 0 ≤ (T' - T) ^ 2 * (4 * T' + 2 * T - 3 * d) := mul_nonneg (sq_nonneg _) (by linarith)
        linarith
/-- the difference decreases in `d` -/
theorem rT_anti {d T T' : ℝ} (hd : 0 ≤ d) (hT : 0 ≤ T) (h : T ≤ T') : rT d T' + rT 0 T ≤ rT 0 T' + rT d T := by
  have h0 : ∀ {x : ℝ}, 0 ≤ x → rT 0 x = 2 * x ^ 3 := fun hx => by unfold rT; rw [sub_zero, pp_of_nonneg hx]; ring
  rw [h0 hT, h0 (hT.trans h)]
  unfold rT
  rcases le_total T' d with h1 | h1
  · rw [pp_of_nonpos (by linarith : T' - d ≤ 0), pp_of_nonpos (by linarith : T - d ≤ 0)]
    have := pow_le_pow_left₀ hT h 3
    linarith
  · rw [pp_of_nonneg (by linarith : 0 ≤ T' - d)]
    rcases le_total T d with h2 | h2
    · rw [pp_of_nonpos (by linarith : T - d ≤ 0)]
      have a1 := pow_le_pow_left₀ hT h2 3
      have a2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd h1 2) hd
      nlinarith
    · rw [pp_of_nonneg (by linarith : 0 ≤ T - d)]
      have a2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT h 2) hd
      nlinarith
end SigmaFifteen.Num
