import Solutions.Sigma15.TriS
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
/-! # Triangles: real lemmas -/
set_option autoImplicit false
namespace SigmaFifteen.Tri
open Real

/-! ## Averages over vertices -/
/-- average over the two ends -/
def a1 (f : ℕ → ℝ) (s : ℝ) : ℝ := (1 - s) * f 0 + s * f 1
def a2 (f : ℕ → ℕ → ℝ) (s t : ℝ) : ℝ := a1 (fun e => a1 (f e) t) s
def a3 (f : ℕ → ℕ → ℕ → ℝ) (s t u : ℝ) : ℝ := a1 (fun e => a2 (f e) t u) s
theorem a1_mono {f g : ℕ → ℝ} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (h : ∀ e < 2, f e ≤ g e) : a1 f s ≤ a1 g s := by
  unfold a1
  have := mul_le_mul_of_nonneg_left (h 0 (by norm_num)) (by linarith [hs.2] : (0 : ℝ) ≤ 1 - s)
  have := mul_le_mul_of_nonneg_left (h 1 (by norm_num)) hs.1
  linarith
theorem a2_mono {f g : ℕ → ℕ → ℝ} {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) (h : ∀ e < 2, ∀ e' < 2, f e e' ≤ g e e') :
    a2 f s t ≤ a2 g s t := a1_mono hs fun e he => a1_mono ht (h e he)
theorem a3_mono {f g : ℕ → ℕ → ℕ → ℝ} {s t u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ e < 2, ∀ e' < 2, ∀ e'' < 2, f e e' e'' ≤ g e e' e'') : a3 f s t u ≤ a3 g s t u := a1_mono hs fun e he => a2_mono ht hu (h e he)
theorem a3_const (c s t u : ℝ) : a3 (fun _ _ _ => c) s t u = c := by simp only [a3, a2, a1]; ring

/-! ## Cosines -/
theorem cos_conv (σ : ℝ) (hσ : |σ| ≤ 1) : ConvexOn ℝ Set.univ fun x : ℝ => x ^ 2 / 2 + σ * cos x := by
  have d1 : deriv (fun x : ℝ => x ^ 2 / 2 + σ * cos x) = fun x => x - σ * sin x := by
    funext x
    have h : HasDerivAt (fun x : ℝ => x ^ 2 / 2 + σ * cos x) (2 * x / 2 + σ * (-sin x)) x := by
      refine HasDerivAt.add ?_ ((hasDerivAt_cos x).const_mul σ)
      have := (hasDerivAt_pow 2 x).div_const 2
      simpa using this
    rw [h.deriv]; ring
  refine convexOn_of_deriv2_nonneg convex_univ (by fun_prop) (by fun_prop) (by rw [d1]; fun_prop) fun x _ => ?_
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id]
  rw [d1]
  have h : HasDerivAt (fun x : ℝ => x - σ * sin x) (1 - σ * cos x) x := (hasDerivAt_id x).sub ((hasDerivAt_sin x).const_mul σ)
  rw [h.deriv]
  have : |σ * cos x| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ hσ (abs_nonneg _) (abs_cos_le_one x)
  linarith [le_abs_self (σ * cos x)]
theorem cos_chord {σ : ℝ} (hσ : |σ| ≤ 1) (a h : ℝ) {g : ℝ} (hg : g ∈ Set.Icc (0 : ℝ) 1) :
    σ * cos (a + g * h) ≤ (1 - g) * (σ * cos a) + g * (σ * cos (a + h)) + h ^ 2 / 8 := by
  have := (cos_conv σ hσ).2 (Set.mem_univ a) (Set.mem_univ (a + h)) (by linarith [hg.2] : (0 : ℝ) ≤ 1 - g) hg.1 (by ring)
  simp only [smul_eq_mul] at this
  rw [show (1 - g) * a + g * (a + h) = a + g * h by ring] at this
  nlinarith [mul_nonneg (sq_nonneg (2 * g - 1)) (sq_nonneg h)]
/-- one step of the angles -/
noncomputable def st : ℝ := π / 1024
theorem st_pos : 0 < st := by unfold st; positivity
theorem st_sq : st ^ 2 / 8 * 2 ^ 20 ≤ 2 := by
  unfold st; have := pi_lt_d2; have := pi_pos
  rw [div_pow]; nlinarith [pi_lt_d2, pi_pos]

/-! ## Squares on an interval -/
theorem sq_le_chord {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (a b : ℝ) : ((1 - s) * a + s * b) ^ 2 ≤ (1 - s) * a ^ 2 + s * b ^ 2 := by
  nlinarith [mul_nonneg (mul_nonneg hs.1 (by linarith [hs.2] : (0 : ℝ) ≤ 1 - s)) (sq_nonneg (a - b))]
theorem chord_le_sq (s a b : ℝ) : (1 - s) * (a ^ 2 - (b - a) ^ 2 / 4) + s * (b ^ 2 - (b - a) ^ 2 / 4) ≤ ((1 - s) * a + s * b) ^ 2 := by
  nlinarith [mul_nonneg (sq_nonneg (2 * s - 1)) (sq_nonneg (b - a))]

/-! ## Angles -/
/-- sides `p`, `q` and angle `θ` between them, opposite side `w` -/
def Law (p q w θ : ℝ) : Prop := w ^ 2 = p ^ 2 + q ^ 2 - 2 * p * q * cos θ
theorem law_ge {p0 p1 q0 q1 s s' w θ τ d : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hs' : s' ∈ Set.Icc (0 : ℝ) 1)
    (hp : 0 < (1 - s) * p0 + s * p1) (hq : 0 < (1 - s') * q0 + s' * q1) (hθ : θ ∈ Set.Icc 0 π) (hτ : τ ∈ Set.Icc 0 π)
    (hw : Law ((1 - s) * p0 + s * p1) ((1 - s') * q0 + s' * q1) w θ) (hd : 1 - cos τ ≤ d)
    (h : ∀ e < 2, ∀ e' < 2, ((if e = 0 then p0 else p1) - (if e' = 0 then q0 else q1)) ^ 2 + 2 * d * ((if e = 0 then p0 else p1) * (if e' = 0 then q0 else q1)) ≤ w ^ 2) :
    τ ≤ θ := by
  by_contra hc
  have hc : cos τ < cos θ := cos_lt_cos_of_nonneg_of_le_pi hθ.1 hτ.2 (not_le.1 hc)
  have m := a2_mono hs hs' h
  simp only [a2, a1, if_true, one_ne_zero, if_false] at m
  have c1 := sq_le_chord hs p0 p1
  have c2 := sq_le_chord hs' q0 q1
  unfold Law at hw
  set p := (1 - s) * p0 + s * p1 with hpd
  set q := (1 - s') * q0 + s' * q1 with hqd
  have e1 : p * q = (1 - s) * ((1 - s') * (p0 * q0) + s' * (p0 * q1)) + s * ((1 - s') * (p1 * q0) + s' * (p1 * q1)) := by rw [hpd, hqd]; ring
  have : w ^ 2 < p ^ 2 + q ^ 2 - 2 * (p * q) + 2 * d * (p * q) := by rw [hw]; nlinarith [mul_pos hp hq]
  nlinarith
theorem law_lt {P Q H K u v w w1 θ τ d : ℝ} (hu : |u| ≤ H / 2) (hv : |v| ≤ K / 2) (hp : 0 < P / 2 + u) (hq : 0 < Q / 2 + v) (hθ : θ ∈ Set.Icc 0 π) (hτ : τ ∈ Set.Icc 0 π)
    (hw : Law (P / 2 + u) (Q / 2 + v) w θ) (h0 : 0 ≤ w) (hw1 : w ≤ w1) (hd0 : 0 ≤ d) (hd : d ≤ 1 - cos τ)
    (h : 4 * w1 ^ 2 + 2 * (|(P - Q) + d * Q| * H) + 2 * (|d * P - (P - Q)| * K) < (P - Q) ^ 2 + 2 * d * (P * Q)) : θ < τ := by
  by_contra hc
  have hc : cos θ ≤ cos τ := cos_le_cos_of_nonneg_of_le_pi hτ.1 hθ.2 (not_lt.1 hc)
  unfold Law at hw
  have hd2 : d ≤ 2 := by linarith [neg_one_le_cos τ]
  have a1 : -(|(P - Q) + d * Q| * (H / 2)) ≤ ((P - Q) + d * Q) * u := by
    have := neg_abs_le (((P - Q) + d * Q) * u); rw [abs_mul] at this
    linarith [mul_le_mul_of_nonneg_left hu (abs_nonneg ((P - Q) + d * Q))]
  have a2 : -(|d * P - (P - Q)| * (K / 2)) ≤ (d * P - (P - Q)) * v := by
    have := neg_abs_le ((d * P - (P - Q)) * v); rw [abs_mul] at this
    linarith [mul_le_mul_of_nonneg_left hv (abs_nonneg (d * P - (P - Q)))]
  have a3 : 0 ≤ (u - v) ^ 2 + 2 * d * (u * v) := by nlinarith [sq_nonneg (u - v), sq_nonneg (u + v)]
  have a4 : (P / 2 + u) ^ 2 + (Q / 2 + v) ^ 2 - 2 * ((P / 2 + u) * (Q / 2 + v)) + 2 * d * ((P / 2 + u) * (Q / 2 + v)) ≤ w ^ 2 := by
    rw [hw]; nlinarith [mul_pos hp hq]
  have a5 : w ^ 2 ≤ w1 ^ 2 := pow_le_pow_left₀ h0 hw1 2
  nlinarith
/-- an angle between `t0` and `t1` steps lies between two neighbors -/
theorem step_of {θ : ℝ} {t0 t1 : ℕ} (h : t0 < t1) (h0 : t0 * st ≤ θ) (h1 : θ ≤ t1 * st) :
    ∃ t : ℕ, t0 ≤ t ∧ t < t1 ∧ ∃ g ∈ Set.Icc (0 : ℝ) 1, θ = (t + g) * st := by
  have hs := st_pos
  have x0 : (t0 : ℝ) ≤ θ / st := (le_div_iff₀ hs).2 h0
  have x1 : θ / st ≤ t1 := (div_le_iff₀ hs).2 h1
  have hx : 0 ≤ θ / st := (Nat.cast_nonneg _).trans x0
  rcases lt_or_ge ⌊θ / st⌋₊ t1 with c | c
  · refine ⟨⌊θ / st⌋₊, Nat.le_floor x0, c, θ / st - ⌊θ / st⌋₊, ⟨by linarith [Nat.floor_le hx], by linarith [Nat.lt_floor_add_one (θ / st)]⟩, ?_⟩
    field_simp; ring
  · have : (t1 : ℝ) ≤ θ / st := (Nat.cast_le.2 c).trans (Nat.floor_le hx)
    have e : θ / st = t1 := le_antisymm x1 this
    refine ⟨t1 - 1, by omega, by omega, 1, ⟨by norm_num, le_rfl⟩, ?_⟩
    rw [Nat.cast_sub (by omega)]; rw [div_eq_iff hs.ne'] at e; rw [e]; push_cast; ring
end SigmaFifteen.Tri
