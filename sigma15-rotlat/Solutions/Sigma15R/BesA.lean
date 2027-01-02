import Solutions.Sigma15R.Far
import Solutions.Sigma14R.RG
import Solutions.Sigma14R.RH
/-! # Bessel functions: recurrence, derivatives, amplitudes, two terms of the phase -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Bes
open MeasureTheory SigmaFourteen.Rotlat

/-- `J_m` for integers `m` -/
def BI (m : ℤ) (x : ℝ) : ℝ := (2 * Real.pi)⁻¹ * ∫ τ in (0 : ℝ)..(2 * Real.pi), Real.cos (m * τ - x * Real.sin τ)
theorem BJ_eq (m : ℕ) (x : ℝ) : FarR.BJ m x = BI m x := by unfold FarR.BJ BI; push_cast; rfl

theorem ii (m : ℤ) (x : ℝ) : IntervalIntegrable (fun τ => Real.cos (m * τ - x * Real.sin τ)) volume 0 (2 * Real.pi) :=
  (by fun_prop : Continuous fun τ : ℝ => Real.cos (m * τ - x * Real.sin τ)).intervalIntegrable _ _

theorem hasDerivAt_BI (m : ℤ) (x : ℝ) : HasDerivAt (BI m) ((BI (m - 1) x - BI (m + 1) x) / 2) x := by
  have h := hasDerivAt_mean (F := fun x τ => Real.cos (m * τ - x * Real.sin τ)) (F' := fun x τ => Real.sin τ * Real.sin (m * τ - x * Real.sin τ))
    (fun z => by fun_prop) (fun z => by fun_prop) (fun z α => by
      have := (((hasDerivAt_id z).mul_const (Real.sin α)).const_sub ((m : ℝ) * α)).cos
      exact this.congr_deriv (by simp; ring)) (fun z α => by
      rw [abs_mul]; exact mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_sin_le_one _)) x
  refine h.congr_deriv ?_
  unfold BI
  rw [← mul_sub, ← intervalIntegral.integral_sub (ii _ _) (ii _ _), mul_div_assoc, ← intervalIntegral.integral_div]
  congr 1
  refine intervalIntegral.integral_congr fun τ _ => ?_
  have e1 : ((m - 1 : ℤ) : ℝ) * τ - x * Real.sin τ = (m * τ - x * Real.sin τ) - τ := by push_cast; ring
  have e2 : ((m + 1 : ℤ) : ℝ) * τ - x * Real.sin τ = (m * τ - x * Real.sin τ) + τ := by push_cast; ring
  rw [e1, e2, Real.cos_sub, Real.cos_add]; ring

theorem rec_BI (m : ℤ) (x : ℝ) : x * (BI (m - 1) x + BI (m + 1) x) = 2 * m * BI m x := by
  have h : ∫ τ in (0 : ℝ)..(2 * Real.pi), (((m : ℝ) - x * Real.cos τ) * Real.cos (m * τ - x * Real.sin τ)) = 0 := by
    have hd : ∀ τ, HasDerivAt (fun τ => Real.sin (m * τ - x * Real.sin τ)) (((m : ℝ) - x * Real.cos τ) * Real.cos (m * τ - x * Real.sin τ)) τ := fun τ =>
      ((((hasDerivAt_id τ).const_mul (m : ℝ)).sub ((Real.hasDerivAt_sin τ).const_mul x)).sin).congr_deriv (by simp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hd τ) ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    have : Real.sin ((m : ℝ) * (2 * Real.pi)) = 0 := by
      rw [show (m : ℝ) * (2 * Real.pi) = ((2 * m : ℤ) : ℝ) * Real.pi by push_cast; ring]; exact Real.sin_int_mul_pi _
    simp [this]
  have e : x * (BI (m - 1) x + BI (m + 1) x) - 2 * m * BI m x = -2 * ((2 * Real.pi)⁻¹ * ∫ τ in (0 : ℝ)..(2 * Real.pi), (((m : ℝ) - x * Real.cos τ) * Real.cos (m * τ - x * Real.sin τ))) := by
    unfold BI
    have : ∀ A B C D : ℝ, x * (A + B) - 2 * m * C = -2 * D → x * ((2 * Real.pi)⁻¹ * A + (2 * Real.pi)⁻¹ * B) - 2 * m * ((2 * Real.pi)⁻¹ * C) = -2 * ((2 * Real.pi)⁻¹ * D) := fun A B C D h => by
      linear_combination (2 * Real.pi)⁻¹ * h
    apply this
    rw [← intervalIntegral.integral_add (ii _ _) (ii _ _), ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (((ii _ _).add (ii _ _)).const_mul x) ((ii _ _).const_mul _)]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    have e1 : ((m - 1 : ℤ) : ℝ) * τ - x * Real.sin τ = (m * τ - x * Real.sin τ) - τ := by push_cast; ring
    have e2 : ((m + 1 : ℤ) : ℝ) * τ - x * Real.sin τ = (m * τ - x * Real.sin τ) + τ := by push_cast; ring
    rw [e1, e2, Real.cos_sub, Real.cos_add]; ring
  rw [h] at e; linarith

theorem BI_neg1 {x : ℝ} (hx : 0 < x) : BI (-1) x = -BI 1 x := by
  have := rec_BI 0 x; norm_num at this
  rcases this with h | h <;> linarith
theorem BI_neg2 {x : ℝ} (hx : 0 < x) : BI (-2) x = BI 2 x := by
  have h1 := rec_BI (-1) x; have h2 := rec_BI 1 x; have h3 := BI_neg1 hx
  norm_num at h1 h2; rw [h3] at h1
  have : x * (BI (-2) x - BI 2 x) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h <;> linarith

theorem BI_zero {x : ℝ} (hx : 0 ≤ x) : BI 0 x = J x := by
  have := mean_wave 0 x
  rw [show (0 : ℝ) ^ 2 + x ^ 2 = x ^ 2 by ring, Real.sqrt_sq hx] at this
  rw [← this]; unfold BI; congr 1
  refine intervalIntegral.integral_congr fun τ _ => ?_
  rw [← Real.cos_neg]; congr 1; push_cast; ring

theorem BI_one {x : ℝ} (hx : 0 < x) : BI 1 x = -J1 x := by
  have h1 := hasDerivAt_BI 0 x
  have h2 : HasDerivAt (BI 0) (J1 x) x := (hasDerivAt_J x).congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds hx] with y hy using BI_zero hy.le)
  have := h1.unique h2
  norm_num at this
  rw [BI_neg1 hx] at this; linarith

/-! ### Two terms of the phase -/
theorem slowG {f f' g g' : ℝ → ℝ} {z0 z : ℝ} (h : z0 ≤ z) (hf : ∀ t, z0 ≤ t → HasDerivAt f (f' t) t) (hg : ∀ t, z0 ≤ t → HasDerivAt g (g' t) t)
    (hb : ∀ t, z0 ≤ t → |f' t| ≤ g' t) : |f z - f z0| ≤ g z - g z0 := by
  have key : ∀ s : ℝ, |s| = 1 → s * (f z - f z0) ≤ g z - g z0 := fun s hs => by
    have a : MonotoneOn (fun t => g t - s * f t) (Set.Ici z0) := monotoneOn_of_deriv_nonneg (convex_Ici z0)
      (fun t ht => ((hg t ht).sub ((hf t ht).const_mul s)).continuousAt.continuousWithinAt)
      (fun t ht => ((hg t (interior_subset ht)).sub ((hf t (interior_subset ht)).const_mul s)).differentiableAt.differentiableWithinAt) (fun t ht => by
        have ht := interior_subset ht
        have e : deriv (fun t => g t - s * f t) t = g' t - s * f' t := ((hg t ht).sub ((hf t ht).const_mul s)).deriv
        rw [e]
        have : s * f' t ≤ g' t := (le_abs_self _).trans (by rw [abs_mul, hs, one_mul]; exact hb t ht)
        linarith)
    have := a Set.self_mem_Ici h h
    simp only at this; linarith
  rw [abs_le]
  have a := key 1 (by simp); have b := key (-1) (by simp)
  constructor <;> linarith

theorem uv_le {z : ℝ} (hz : 188 ≤ z) : u z ^ 2 + v z ^ 2 ≤ (7985 / 10000) ^ 2 := by
  have h := (energy (by norm_num) hz).trans E188
  have : 1 ≤ Real.exp (1 / (4 * z)) := Real.one_le_exp (by positivity)
  nlinarith [sq_nonneg (u z), sq_nonneg (v z)]
/-- `u`, `v` in a turned frame -/
theorem turn_le {z c s : ℝ} (hz : 188 ≤ z) (h : c ^ 2 + s ^ 2 = 1) : |u z * c + v z * s| ≤ 7985 / 10000 := by
  refine abs_le_of_sq_le_sq ?_ (by norm_num)
  have := uv_le hz
  nlinarith [sq_nonneg (u z * s - v z * c)]

def At (t : ℝ) : ℝ := Am t + Bm t / (8 * t) + (u t * Real.cos t + v t * Real.sin t) / (16 * t ^ 2)
def Bt (t : ℝ) : ℝ := Bm t - Am t / (8 * t) + (u t * Real.sin t - v t * Real.cos t) / (16 * t ^ 2)

theorem dinv {t : ℝ} (ht : 0 < t) : HasDerivAt (fun t : ℝ => -(7985 / 120000) / t ^ 2) (7985 / 60000 / t ^ 3) t := by
  have := ((hasDerivAt_pow 2 t).inv (by positivity)).const_mul (-(7985 / 120000 : ℝ))
  refine (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
  · simp [div_eq_mul_inv]
  · field_simp; ring

theorem hAt {t : ℝ} (ht : 188 ≤ t) : HasDerivAt At (-(u t * Real.cos t) / (32 * t ^ 3) - u t * Real.sin t / (64 * t ^ 4) - (u t * Real.cos t + v t * Real.sin t) / (8 * t ^ 3)) t := by
  have p : 0 < t := by linarith
  have hu := hasDerivAt_u p; have hv := hasDerivAt_v p; have hc := Real.hasDerivAt_cos t; have hs := Real.hasDerivAt_sin t
  have h1 := (hu.mul hc).sub (hv.mul hs)
  have h2 := ((hu.mul hs).add (hv.mul hc)).div ((hasDerivAt_id t).const_mul 8) (by simp; positivity)
  have h3 := ((hu.mul hc).add (hv.mul hs)).div ((hasDerivAt_pow 2 t).const_mul 16) (by positivity)
  refine ((h1.add h2).add h3).congr_deriv ?_
  simp; field_simp; ring
theorem hBt {t : ℝ} (ht : 188 ≤ t) : HasDerivAt Bt (-(u t * Real.sin t) / (32 * t ^ 3) + u t * Real.cos t / (64 * t ^ 4) - (u t * Real.sin t - v t * Real.cos t) / (8 * t ^ 3)) t := by
  have p : 0 < t := by linarith
  have hu := hasDerivAt_u p; have hv := hasDerivAt_v p; have hc := Real.hasDerivAt_cos t; have hs := Real.hasDerivAt_sin t
  have h1 := (hu.mul hs).add (hv.mul hc)
  have h2 := ((hu.mul hc).sub (hv.mul hs)).div ((hasDerivAt_id t).const_mul 8) (by simp; positivity)
  have h3 := ((hu.mul hs).sub (hv.mul hc)).div ((hasDerivAt_pow 2 t).const_mul 16) (by positivity)
  refine ((h1.sub h2).add h3).congr_deriv ?_
  simp; field_simp; ring

theorem rem3 {t x y : ℝ} (ht : 188 ≤ t) (hx : |x| ≤ 7985 / 10000) (hy : |y| ≤ 7985 / 10000) {w : ℝ} (hw : |w| ≤ 7985 / 10000) :
    |-x / (32 * t ^ 3) + w / (64 * t ^ 4) - y / (8 * t ^ 3)| ≤ 7985 / 60000 / t ^ 3 := by
  have p : 0 < t := by linarith
  have e : -x / (32 * t ^ 3) + w / (64 * t ^ 4) - y / (8 * t ^ 3) = (-x / 32 + w / (64 * t) - y / 8) / t ^ 3 := by field_simp
  rw [e, abs_div, abs_of_pos (by positivity : 0 < t ^ 3)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hw' : |w / (64 * t)| ≤ 1 / 12000 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 64 * t), div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  rw [abs_le] at *; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2, hw'.1, hw'.2]

theorem uc_le {t c : ℝ} (ht : 188 ≤ t) (h : |c| ≤ 1) : |u t * c| ≤ 7985 / 10000 := by
  have h1 : |u t| ≤ 7985 / 10000 := by have := turn_le (c := 1) (s := 0) ht (by norm_num); simpa using this
  rw [abs_mul]; nlinarith [abs_nonneg (u t), abs_nonneg c]
theorem vc_le {t c : ℝ} (ht : 188 ≤ t) (h : |c| ≤ 1) : |v t * c| ≤ 7985 / 10000 := by
  have h1 : |v t| ≤ 7985 / 10000 := by have := turn_le (c := 0) (s := 1) ht (by norm_num); simpa using this
  rw [abs_mul]; nlinarith [abs_nonneg (v t), abs_nonneg c]

theorem At_near {z : ℝ} (hz : 188 ≤ z) : |At z - At 188| ≤ 19 / 10 ^ 7 := by
  refine (slowG (g := fun t => -(7985 / 120000) / t ^ 2) hz (fun t ht => hAt ht) (fun t ht => dinv (by linarith)) fun t ht => ?_).trans ?_
  · have := rem3 (x := u t * Real.cos t) (y := u t * Real.cos t + v t * Real.sin t) (w := -(u t * Real.sin t)) ht (uc_le ht (Real.abs_cos_le_one t)) (turn_le ht (Real.cos_sq_add_sin_sq t))
      (by rw [abs_neg]; exact uc_le ht (Real.abs_sin_le_one t))
    rwa [neg_div (64 * t ^ 4), ← sub_eq_add_neg] at this
  · have : 0 ≤ 7985 / 120000 / z ^ 2 := by positivity
    rw [neg_div]; norm_num at this ⊢; linarith
theorem Bt_near {z : ℝ} (hz : 188 ≤ z) : |Bt z - Bt 188| ≤ 19 / 10 ^ 7 := by
  refine (slowG (g := fun t => -(7985 / 120000) / t ^ 2) hz (fun t ht => hBt ht) (fun t ht => dinv (by linarith)) fun t ht => ?_).trans ?_
  · exact rem3 (x := u t * Real.sin t) (y := u t * Real.sin t - v t * Real.cos t) ht (uc_le ht (Real.abs_sin_le_one t))
      (by have := turn_le (c := Real.sin t) (s := -Real.cos t) ht (by rw [neg_sq]; exact Real.sin_sq_add_cos_sq t); rwa [mul_neg, ← sub_eq_add_neg] at this)
      (uc_le ht (Real.abs_cos_le_one t))
  · have : 0 ≤ 7985 / 120000 / z ^ 2 := by positivity
    rw [neg_div]; norm_num at this ⊢; linarith

/-- `1 / √π` -/
def cc : ℝ := 5641896 / 10 ^ 7
theorem At188 : |At 188 - cc| ≤ 21 / 10 ^ 7 := by
  have a := abs_le.1 Am188; have b := abs_le.1 Bm188
  have h : |u 188 * Real.cos 188 + v 188 * Real.sin 188 - (2275249013821 / 10 ^ 13 * (879702927248347 / 10 ^ 15) + 7647575324402 / 10 ^ 13 * (188 * (-2529381218149) / 10 ^ 15))| ≤ 1 / 10 ^ 7 := by
    have h1 := mul_near u188 c188 (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)
    have h2 := mul_near v188 s188 (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)
    have h1 := abs_le.1 h1; have h2 := abs_le.1 h2
    rw [abs_le]; constructor <;> norm_num at h1 h2 ⊢ <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have h := abs_le.1 h
  unfold At cc; rw [abs_le]; constructor <;> norm_num at a b h ⊢ <;> linarith [a.1, a.2, b.1, b.2, h.1, h.2]
theorem Bt188 : |Bt 188 - cc| ≤ 21 / 10 ^ 7 := by
  have a := abs_le.1 Am188; have b := abs_le.1 Bm188
  have h : |u 188 * Real.sin 188 - v 188 * Real.cos 188 - (2275249013821 / 10 ^ 13 * (188 * (-2529381218149) / 10 ^ 15) - 7647575324402 / 10 ^ 13 * (879702927248347 / 10 ^ 15))| ≤ 1 / 10 ^ 7 := by
    have h1 := mul_near u188 s188 (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)
    have h2 := mul_near v188 c188 (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> norm_num) (by norm_num)
    have h1 := abs_le.1 h1; have h2 := abs_le.1 h2
    rw [abs_le]; constructor <;> norm_num at h1 h2 ⊢ <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have h := abs_le.1 h
  unfold Bt cc; rw [abs_le]; constructor <;> norm_num at a b h ⊢ <;> linarith [a.1, a.2, b.1, b.2, h.1, h.2]

/-- `cos z + sin z`, `cos z - sin z` -/
def cp (z : ℝ) : ℝ := cc * (Real.cos z + Real.sin z)
def cq (z : ℝ) : ℝ := cc * (Real.cos z - Real.sin z)

theorem pq_near {z : ℝ} (hz : 188 ≤ z) : |u z + v z / (8 * z) + u z / (16 * z ^ 2) - cp z| ≤ 6 / 10 ^ 6 ∧ |v z - u z / (8 * z) - v z / (16 * z ^ 2) - cq z| ≤ 6 / 10 ^ 6 := by
  have p : 0 < z := by linarith
  have a : |At z - cc| ≤ 4 / 10 ^ 6 := by have := abs_le.1 (At_near hz); have := abs_le.1 At188; rw [abs_le]; constructor <;> norm_num at * <;> linarith
  have b : |Bt z - cc| ≤ 4 / 10 ^ 6 := by have := abs_le.1 (Bt_near hz); have := abs_le.1 Bt188; rw [abs_le]; constructor <;> norm_num at * <;> linarith
  have cs := Real.sin_sq_add_cos_sq z
  have key : ∀ x y c s : ℝ, |x| ≤ 4 / 10 ^ 6 → |y| ≤ 4 / 10 ^ 6 → c ^ 2 + s ^ 2 = 1 → |x * c + y * s| ≤ 6 / 10 ^ 6 := fun x y c s hx hy h => by
    refine abs_le_of_sq_le_sq ?_ (by norm_num)
    have hx := sq_le_sq' (abs_le.1 hx).1 (abs_le.1 hx).2; have hy := sq_le_sq' (abs_le.1 hy).1 (abs_le.1 hy).2
    nlinarith [sq_nonneg (x * s - y * c)]
  constructor
  · have e : u z + v z / (8 * z) + u z / (16 * z ^ 2) - cp z = (At z - cc) * Real.cos z + (Bt z - cc) * Real.sin z := by
      unfold At Bt cp Am Bm; field_simp
      linear_combination (-8 * (16 * u z * z ^ 2 + 2 * z * v z + u z)) * cs
    rw [e]; exact key _ _ _ _ a b (by linarith)
  · have e : v z - u z / (8 * z) - v z / (16 * z ^ 2) - cq z = (Bt z - cc) * Real.cos z + (At z - cc) * (-Real.sin z) := by
      unfold At Bt cq Am Bm; field_simp
      linear_combination (-8 * (16 * v z * z ^ 2 - 2 * z * u z - v z)) * cs
    rw [e]; exact key _ _ _ _ b a (by rw [neg_sq]; linarith)

/-- **`J_0` and `J_1` with two terms** -/
theorem J0_near {z : ℝ} (hz : 188 ≤ z) : |√z * BI 0 z - (cp z - cq z / (8 * z))| ≤ 1 / 10 ^ 5 := by
  have p : 0 < z := by linarith
  obtain ⟨h1, h2⟩ := pq_near hz
  have e : √z * BI 0 z - (cp z - cq z / (8 * z)) = (u z + v z / (8 * z) + u z / (16 * z ^ 2) - cp z) - (v z - u z / (8 * z) - v z / (16 * z ^ 2) - cq z) * (1 / (8 * z))
      - (u z * 1) * (5 / (64 * z ^ 2)) - (v z * 1) * (1 / (128 * z ^ 3)) := by
    rw [BI_zero p.le]; change u z - _ = _; field_simp; ring
  have b1 := uc_le (c := 1) hz (by simp); have b2 := vc_le (c := 1) hz (by simp)
  have k : ∀ x y a b : ℝ, |x| ≤ a → 0 ≤ y → y ≤ b → 0 ≤ a → |x * y| ≤ a * b := fun x y a b hx hy hb ha => by
    rw [abs_mul, abs_of_nonneg hy]; exact mul_le_mul hx hb hy ha
  have t1 := abs_le.1 (k _ (1 / (8 * z)) _ (1 / 1504) h2 (by positivity) (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith) (by norm_num))
  have t2 := abs_le.1 (k _ (5 / (64 * z ^ 2)) _ (5 / (64 * 188 ^ 2)) b1 (by positivity) (by gcongr) (by norm_num))
  have t3 := abs_le.1 (k _ (1 / (128 * z ^ 3)) _ (1 / (128 * 188 ^ 3)) b2 (by positivity) (by gcongr) (by norm_num))
  have h1 := abs_le.1 h1
  rw [e, abs_le]; norm_num at *; constructor <;> linarith
theorem J1_near {z : ℝ} (hz : 188 ≤ z) : |√z * BI 1 z - (3 * cp z / (8 * z) - cq z)| ≤ 1 / 10 ^ 5 := by
  have p : 0 < z := by linarith
  obtain ⟨h1, h2⟩ := pq_near hz
  have hv : √z * BI 1 z = u z / (2 * z) - v z := by
    have s0 : √z ≠ 0 := (Real.sqrt_pos.2 p).ne'
    have hs : √z ^ 2 = z := Real.sq_sqrt p.le
    rw [BI_one p]; unfold u v
    have : √z * J z / (2 * z) = J z / (2 * √z) := by rw [div_eq_div_iff (by positivity) (by positivity)]; linear_combination (2 * J z) * hs
    rw [this]; ring
  have e : √z * BI 1 z - (3 * cp z / (8 * z) - cq z) = (u z + v z / (8 * z) + u z / (16 * z ^ 2) - cp z) * (3 / (8 * z)) - (v z - u z / (8 * z) - v z / (16 * z ^ 2) - cq z)
      - (v z * 1) * (7 / (64 * z ^ 2)) - (u z * 1) * (3 / (128 * z ^ 3)) := by
    rw [hv]; field_simp; ring
  have b1 := uc_le (c := 1) hz (by simp); have b2 := vc_le (c := 1) hz (by simp)
  have k : ∀ x y a b : ℝ, |x| ≤ a → 0 ≤ y → y ≤ b → 0 ≤ a → |x * y| ≤ a * b := fun x y a b hx hy hb ha => by
    rw [abs_mul, abs_of_nonneg hy]; exact mul_le_mul hx hb hy ha
  have t1 := abs_le.1 (k _ (3 / (8 * z)) _ (3 / 1504) h1 (by positivity) (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith) (by norm_num))
  have t2 := abs_le.1 (k _ (7 / (64 * z ^ 2)) _ (7 / (64 * 188 ^ 2)) b2 (by positivity) (by gcongr) (by norm_num))
  have t3 := abs_le.1 (k _ (3 / (128 * z ^ 3)) _ (3 / (128 * 188 ^ 3)) b1 (by positivity) (by gcongr) (by norm_num))
  have h2 := abs_le.1 h2
  rw [e, abs_le]; norm_num at *; constructor <;> linarith

/-! ### The recurrence with errors -/
set_option maxHeartbeats 1000000 in
/-- **Stability**: a sequence that satisfies the recurrence up to errors `ρ` stays small. -/
theorem rec_stable {x T ρ : ℝ} {M : ℕ} (hx : (M : ℝ) + 1 < x) (hρ : 0 ≤ ρ) (hT : 0 ≤ T) {a : ℕ → ℝ}
    (h0 : a 0 ^ 2 + a 1 ^ 2 - 2 / x * a 0 * a 1 ≤ T ^ 2) (h : ∀ m < M, |a (m + 2) - (2 * (m + 1) / x * a (m + 1) - a m)| ≤ ρ) :
    ∀ m ≤ M, |a m| ≤ (T + m * ρ) * (x / (x - m - 1)) ∧ |a (m + 1)| ≤ (T + m * ρ) * (x / (x - m - 1)) := by
  have M0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have x0 : 0 < x := by linarith
  have W : ∀ m ≤ M, (a m ^ 2 + a (m + 1) ^ 2 - 2 * (m + 1) / x * a m * a (m + 1)) * (x - m) ≤ x * (T + m * ρ) ^ 2 := by
    intro m
    induction m with
    | zero => intro _; norm_num; nlinarith
    | succ m ih =>
      intro hm
      have ih := ih (by omega)
      have hr := h m (by omega)
      have hm' : (m : ℝ) + 1 ≤ M := by exact_mod_cast hm
      set p := a m; set q := a (m + 1); set r := a (m + 2)
      set l := 2 * ((m : ℝ) + 1) / x with hl
      set d := r - (l * q - p) with hd
      have er : r = l * q - p + d := by rw [hd]; ring
      set w := p ^ 2 + q ^ 2 - l * p * q with hw
      have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      have l0 : 0 ≤ l := by positivity
      have lx : l * x = 2 * (m + 1) := by rw [hl]; field_simp
      have l2 : l < 2 := by rw [hl, div_lt_iff₀ x0]; linarith
      set U := T + m * ρ with hU
      have U0 : 0 ≤ U := by positivity
      -- the form at the next place with the old factor
      have w' : q ^ 2 + r ^ 2 - l * q * r = w + 2 * d * (l * q / 2 - p) + d ^ 2 := by rw [er, hw]; ring
      have hsq : (l * q / 2 - p) ^ 2 ≤ w := by
        have : 0 ≤ q ^ 2 * (1 - l ^ 2 / 4) := mul_nonneg (sq_nonneg q) (by nlinarith)
        rw [hw]; nlinarith
      have hw0 : 0 ≤ w := (sq_nonneg _).trans hsq
      have xm : 0 < x - m := by linarith
      -- `G = √(x / (x - m)) U`
      set S := √(x * (x - m)) with hS
      have S0 : 0 < S := Real.sqrt_pos.2 (by positivity)
      have SS : S ^ 2 = x * (x - m) := Real.sq_sqrt (by positivity)
      set G := U * S / (x - m) with hG
      have G2 : G ^ 2 * (x - m) = x * U ^ 2 := by rw [hG, div_pow, mul_pow, SS]; field_simp
      have wG : w ≤ G ^ 2 := by
        have : w * (x - m) ≤ G ^ 2 * (x - m) := by rw [G2]; exact ih
        exact le_of_mul_le_mul_right this xm
      have G0 : 0 ≤ G := by positivity
      have hk : |l * q / 2 - p| ≤ G := abs_le_of_sq_le_sq (hsq.trans wG) G0
      set g := S / (x - m) with hg
      have g1 : 1 ≤ g := by
        rw [hg, le_div_iff₀ xm, one_mul]
        refine Real.le_sqrt_of_sq_le ?_
        nlinarith
      have Gg : G = U * g := by rw [hG, hg]; ring
      have step1 : q ^ 2 + r ^ 2 - l * q * r ≤ (G + ρ * g) ^ 2 := by
        rw [w']
        have a1 : 2 * d * (l * q / 2 - p) ≤ 2 * ρ * G := by
          have := abs_mul d (l * q / 2 - p)
          have h1 : |d| * |l * q / 2 - p| ≤ ρ * G := mul_le_mul hr hk (abs_nonneg _) hρ
          have := le_abs_self (d * (l * q / 2 - p)); nlinarith
        have a2 : d ^ 2 ≤ ρ ^ 2 := by have := sq_le_sq' (abs_le.1 hr).1 (abs_le.1 hr).2; exact this
        have a3 : ρ ≤ ρ * g := by nlinarith
        nlinarith
      have e3 : (G + ρ * g) ^ 2 * (x - m) = x * (U + ρ) ^ 2 := by
        rw [Gg, show U * g + ρ * g = (U + ρ) * g by ring, mul_pow, hg, div_pow, SS]; field_simp
      have w3 : (q ^ 2 + r ^ 2 - l * q * r) * (x - m) ≤ x * (U + ρ) ^ 2 := by rw [← e3]; exact mul_le_mul_of_nonneg_right step1 xm.le
      -- the new factor
      have step2 : (q ^ 2 + r ^ 2 - (l + 2 / x) * q * r) * (x - (m + 1)) ≤ (q ^ 2 + r ^ 2 - l * q * r) * (x - m) := by
        have h2 : 2 / x * x = 2 := by field_simp
        have h3 : 2 / x * (m + 1) = l := by rw [hl]; ring
        have e : (q ^ 2 + r ^ 2 - l * q * r) * (x - m) - (q ^ 2 + r ^ 2 - (l + 2 / x) * q * r) * (x - (m + 1)) = (1 - l / 2) * (q + r) ^ 2 + l / 2 * (q - r) ^ 2 := by
          linear_combination (q * r) * h2 - (q * r) * h3
        have : 0 ≤ (1 - l / 2) * (q + r) ^ 2 + l / 2 * (q - r) ^ 2 := by
          have : 0 ≤ 1 - l / 2 := by linarith
          positivity
        linarith
      have e4 : 2 * (((m + 1 : ℕ) : ℝ) + 1) / x = l + 2 / x := by rw [hl]; push_cast; ring
      rw [e4]; push_cast
      refine (step2.trans w3).trans (le_of_eq ?_)
      rw [hU]; ring
  intro m hm
  have hm' : (m : ℝ) ≤ M := by exact_mod_cast hm
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have w := W m hm
  have U0 : 0 ≤ T + m * ρ := by positivity
  have x1 : 0 < x - m - 1 := by linarith
  have xm : 0 < x - m := by linarith
  set U := T + m * ρ
  set l := 2 * ((m : ℝ) + 1) / x with hl
  have lx : l * x = 2 * (m + 1) := by rw [hl]; field_simp
  have fin : ∀ p q : ℝ, (p ^ 2 + q ^ 2 - l * p * q) * (x - m) ≤ x * U ^ 2 → |p| ≤ U * (x / (x - m - 1)) := fun p q w => by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have h1 : p ^ 2 * (1 - l ^ 2 / 4) ≤ p ^ 2 + q ^ 2 - l * p * q := by nlinarith [sq_nonneg (q - l * p / 2)]
    have h2 : p ^ 2 * (1 - l ^ 2 / 4) * (x - m) ≤ x * U ^ 2 := (mul_le_mul_of_nonneg_right h1 xm.le).trans w
    have h3 : p ^ 2 * ((x - m - 1) * (x + m + 1)) * (x - m) ≤ x ^ 3 * U ^ 2 := by
      have e : p ^ 2 * ((x - m - 1) * (x + m + 1)) * (x - m) = x ^ 2 * (p ^ 2 * (1 - l ^ 2 / 4) * (x - m)) := by
        linear_combination (p ^ 2 * (x - m)) * ((l * x + 2 * (m + 1)) / 4) * lx
      rw [e]; nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg x)]
    rw [mul_pow, div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    have h4 : p ^ 2 * (x - m - 1) ^ 2 * x ≤ p ^ 2 * ((x - m - 1) * (x + m + 1)) * (x - m) := by
      have : (x - m - 1) * x ≤ (x + m + 1) * (x - m) := by nlinarith
      have := mul_le_mul_of_nonneg_left this (mul_nonneg (sq_nonneg p) x1.le)
      nlinarith
    have h5 : p ^ 2 * (x - m - 1) ^ 2 * x ≤ U ^ 2 * x ^ 2 * x := by nlinarith
    exact le_of_mul_le_mul_right h5 x0
  exact ⟨fin _ _ w, fin _ _ (by rw [show a (m + 1) ^ 2 + a m ^ 2 - l * a (m + 1) * a m = a m ^ 2 + a (m + 1) ^ 2 - l * a m * a (m + 1) by ring]; exact w)⟩

/-- the recurrence of the Bessel functions, solved for the next one -/
theorem BI_next (m : ℕ) {x : ℝ} (hx : 0 < x) : BI ((m + 2 : ℕ) : ℤ) x = 2 * (m + 1) / x * BI ((m + 1 : ℕ) : ℤ) x - BI (m : ℤ) x := by
  have := rec_BI (m + 1) x
  rw [show (m : ℤ) + 1 - 1 = m by ring, show (m : ℤ) + 1 + 1 = (m + 2 : ℕ) by push_cast; ring] at this
  push_cast at this ⊢
  field_simp; linarith

/-- **the amplitudes** -/
theorem BI_amp {x : ℝ} (hx : 188 ≤ x) {m : ℕ} (hm : (m : ℝ) + 1 < x) : |BI m x| ≤ 7997 / 10000 / √x * (x / (x - m - 1)) := by
  have p : 0 < x := by linarith
  have s0 := Real.sqrt_pos.2 p
  have ss : √x ^ 2 = x := Real.sq_sqrt p.le
  have h := rec_stable (M := m) (T := 7997 / 10000 / √x) (ρ := 0) hm le_rfl (by positivity) (a := fun m => BI (m : ℤ) x) (by
    simp only [Nat.cast_zero, Nat.cast_one]
    have e0 : BI 0 x = u x / √x := by rw [BI_zero p.le]; unfold u; field_simp
    have e1 : BI 1 x = (u x / (2 * x) - v x) / √x := by
      rw [BI_one p]; unfold u v; field_simp; rw [ss]; ring
    rw [e0, e1, div_pow (7997 / 10000 : ℝ), ss]
    have e : (u x / √x) ^ 2 + ((u x / (2 * x) - v x) / √x) ^ 2 - 2 / x * (u x / √x) * ((u x / (2 * x) - v x) / √x) =
        (u x ^ 2 + v x ^ 2 + (u x * v x) / x - 3 / 4 * u x ^ 2 / x ^ 2) / x := by
      field_simp; rw [ss]; field_simp; ring
    rw [e]
    refine div_le_div_of_nonneg_right ?_ p.le
    have h1 := uv_le hx
    have h2 : u x * v x / x ≤ (7985 / 10000) ^ 2 / 2 / 188 := by
      rw [div_le_div_iff₀ p (by norm_num)]
      nlinarith [sq_nonneg (u x - v x), sq_nonneg (u x + v x)]
    have h3 : 0 ≤ 3 / 4 * u x ^ 2 / x ^ 2 := by positivity
    norm_num at h1 h2 ⊢; linarith) (fun m _ => by
    rw [BI_next m p]; simp) m le_rfl
  simpa using h.1

/-- values for `m ≤ 62` in one form -/
theorem BI_amp62 {x X : ℝ} (hX : 188 ≤ X) (hx : X ≤ x) {m : ℕ} (hm : m ≤ 62) : |BI m x| ≤ 7997 / 10000 / √x * (X / (X - 63)) := by
  have hm' : (m : ℝ) ≤ 62 := by exact_mod_cast hm
  refine (BI_amp (hX.trans hx) (by linarith)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

def D1 (m : ℕ) (x : ℝ) : ℝ := (BI ((m : ℤ) - 1) x - BI ((m : ℤ) + 1) x) / 2
def D2 (m : ℕ) (x : ℝ) : ℝ := ((BI ((m : ℤ) - 1 - 1) x - BI ((m : ℤ) - 1 + 1) x) / 2 - (BI ((m : ℤ) + 1 - 1) x - BI ((m : ℤ) + 1 + 1) x) / 2) / 2
theorem hasDerivAt_D1 (m : ℕ) (x : ℝ) : HasDerivAt (D1 m) (D2 m x) x := ((hasDerivAt_BI _ x).sub (hasDerivAt_BI _ x)).div_const 2
theorem hasDerivAt_BJ (m : ℕ) (x : ℝ) : HasDerivAt (FarR.BJ m) (D1 m x) x := by
  have : FarR.BJ m = BI m := funext fun x => BJ_eq m x
  rw [this]; exact hasDerivAt_BI _ x

theorem amp_all {x X : ℝ} (hX : 188 ≤ X) (hx : X ≤ x) {m : ℤ} (h1 : -2 ≤ m) (h2 : m ≤ 62) : |BI m x| ≤ 7997 / 10000 / √x * (X / (X - 63)) := by
  have p : 0 < x := by linarith
  rcases le_or_gt 0 m with h | h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    exact BI_amp62 hX hx (by omega)
  · have : m = -1 ∨ m = -2 := by omega
    rcases this with rfl | rfl
    · rw [BI_neg1 p, abs_neg]; exact BI_amp62 (m := 1) hX hx (by norm_num)
    · rw [BI_neg2 p]; exact BI_amp62 (m := 2) hX hx (by norm_num)
theorem D1_le {x X : ℝ} (hX : 188 ≤ X) (hx : X ≤ x) {m : ℕ} (hm : m ≤ 60) : |D1 m x| ≤ 7997 / 10000 / √x * (X / (X - 63)) := by
  have a := abs_le.1 (amp_all hX hx (m := (m : ℤ) - 1) (by omega) (by omega)); have b := abs_le.1 (amp_all hX hx (m := (m : ℤ) + 1) (by omega) (by omega))
  unfold D1; rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
theorem D2_le {x X : ℝ} (hX : 188 ≤ X) (hx : X ≤ x) {m : ℕ} (hm : m ≤ 60) : |D2 m x| ≤ 7997 / 10000 / √x * (X / (X - 63)) := by
  have a := abs_le.1 (amp_all hX hx (m := (m : ℤ) - 1 - 1) (by omega) (by omega)); have b := abs_le.1 (amp_all hX hx (m := (m : ℤ) - 1 + 1) (by omega) (by omega))
  have c := abs_le.1 (amp_all hX hx (m := (m : ℤ) + 1 - 1) (by omega) (by omega)); have d := abs_le.1 (amp_all hX hx (m := (m : ℤ) + 1 + 1) (by omega) (by omega))
  unfold D2; rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2, d.1, d.2]
end SigmaFifteen.Bes
