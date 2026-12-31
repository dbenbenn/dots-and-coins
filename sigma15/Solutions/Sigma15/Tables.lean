import Solutions.Sigma15.Model
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
/-!
# Tables per disk and box: `√σ`, `R`, `φ` as quadratic models with a remainder

`Near f m ε`: `|f - m| ≤ ε` on the box. Sums and products are computed; roots, quotients and angles are guessed and checked by multiplying back (`check/crit3.py`).
`lift m c` is the polar angle of `c` within a half turn of `m`: one measurable function for a whole region, as `Arcs.dig_fN` wants it.
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Model
open SigmaFourteen Rule

def Near (f : ℝ → ℝ → ℝ) (m : Q2) (ε : ℝ) : Prop := ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 → |f x y - m.eval x y| ≤ ε

namespace Q2
def sup (m : Q2) : ℝ := |m.b| + m.l1 + m.l2
def add (m n : Q2) : Q2 := ⟨m.b + n.b, m.x + n.x, m.y + n.y, m.xx + n.xx, m.yy + n.yy, m.xy + n.xy⟩
def smul (c : ℝ) (m : Q2) : Q2 := ⟨c * m.b, c * m.x, c * m.y, c * m.xx, c * m.yy, c * m.xy⟩
def const (c : ℝ) : Q2 := ⟨c, 0, 0, 0, 0, 0⟩
/-- the product without the terms of degree 3 and 4 -/
def mul (m n : Q2) : Q2 := ⟨m.b * n.b, m.b * n.x + m.x * n.b, m.b * n.y + m.y * n.b, m.b * n.xx + m.xx * n.b + m.x * n.x, m.b * n.yy + m.yy * n.b + m.y * n.y,
  m.b * n.xy + m.xy * n.b + m.x * n.y + m.y * n.x⟩
/-- the bound for what `mul` drops -/
def cut (m n : Q2) : ℝ := m.l1 * n.l2 + m.l2 * n.l1 + m.l2 * n.l2
theorem l1_nonneg (m : Q2) : 0 ≤ m.l1 := by unfold l1; positivity
theorem l2_nonneg (m : Q2) : 0 ≤ m.l2 := by unfold l2; positivity
theorem sup_nonneg (m : Q2) : 0 ≤ m.sup := by unfold sup l1 l2; positivity
theorem le_sup (m : Q2) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |m.eval x y| ≤ m.sup :=
  (abs3 _ _ _).trans (add_le_add (add_le_add le_rfl (m.bounds hx hy).1) (m.bounds hx hy).2)
theorem low (m : Q2) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : m.b - m.l1 - m.l2 ≤ m.eval x y ∧ m.eval x y ≤ m.b + m.l1 + m.l2 := by
  have h := m.bounds hx hy
  have h1 := abs_le.1 h.1; have h2 := abs_le.1 h.2
  unfold eval; constructor <;> linarith
theorem eval_add (m n : Q2) (x y : ℝ) : (m.add n).eval x y = m.eval x y + n.eval x y := by simp only [eval, add, lin, quad]; ring
theorem eval_smul (c : ℝ) (m : Q2) (x y : ℝ) : (m.smul c).eval x y = c * m.eval x y := by simp only [eval, smul, lin, quad]; ring
theorem eval_const (c x y : ℝ) : (const c).eval x y = c := by simp only [eval, const, lin, quad]; ring
theorem eval_mul (m n : Q2) (x y : ℝ) : m.eval x y * n.eval x y - (m.mul n).eval x y = m.lin x y * n.quad x y + m.quad x y * n.lin x y + m.quad x y * n.quad x y := by
  simp only [eval, mul, lin, quad]; ring
theorem mul_cut (m n : Q2) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |m.eval x y * n.eval x y - (m.mul n).eval x y| ≤ m.cut n := by
  have a := m.bounds hx hy; have b := n.bounds hx hy
  rw [eval_mul]
  exact (abs3 _ _ _).trans (add_le_add (add_le_add (mul_leB a.1 b.2) (mul_leB a.2 b.1)) (mul_leB a.2 b.2))
end Q2

namespace Near
variable {f g : ℝ → ℝ → ℝ} {m n : Q2} {ε η : ℝ}

theorem refl (m : Q2) : Near m.eval m 0 := fun x y _ _ => by simp
theorem const (c : ℝ) : Near (fun _ _ => c) (Q2.const c) 0 := fun x y _ _ => by simp [Q2.eval_const]
theorem const' {c c' ε : ℝ} (h : |c - c'| ≤ ε) : Near (fun _ _ => c) (Q2.const c') ε := fun x y _ _ => by simpa [Q2.eval_const] using h
theorem mono (h : Near f m ε) (hε : ε ≤ η) : Near f m η := fun x y hx hy => (h x y hx hy).trans hε
theorem nonneg (h : Near f m ε) : 0 ≤ ε := (abs_nonneg _).trans (h 0 0 (by simp) (by simp))
theorem add (h : Near f m ε) (h' : Near g n η) : Near (fun x y => f x y + g x y) (m.add n) (ε + η) := fun x y hx hy => by
  rw [Q2.eval_add, show f x y + g x y - (m.eval x y + n.eval x y) = (f x y - m.eval x y) + (g x y - n.eval x y) by ring]
  exact (abs_add_le _ _).trans (add_le_add (h x y hx hy) (h' x y hx hy))
theorem smul (c : ℝ) (h : Near f m ε) : Near (fun x y => c * f x y) (m.smul c) (|c| * ε) := fun x y hx hy => by
  rw [Q2.eval_smul, ← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left (h x y hx hy) (abs_nonneg _)
theorem mul (h : Near f m ε) (h' : Near g n η) : Near (fun x y => f x y * g x y) (m.mul n) (m.cut n + (ε * (n.sup + η) + m.sup * η)) := fun x y hx hy => by
  have a := h x y hx hy; have b := h' x y hx hy
  have e : f x y * g x y - (m.mul n).eval x y = (m.eval x y * n.eval x y - (m.mul n).eval x y) + ((f x y - m.eval x y) * g x y + m.eval x y * (g x y - n.eval x y)) := by ring
  have g1 : |g x y| ≤ n.sup + η := by
    have := abs_add_le (n.eval x y) (g x y - n.eval x y)
    rw [add_sub_cancel] at this; exact this.trans (add_le_add (n.le_sup hx hy) b)
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add (m.mul_cut n hx hy) ((abs_add_le _ _).trans (add_le_add (mul_leB a g1) (mul_leB (m.le_sup hx hy) b))))
/-- the distance to another model -/
theorem toModel (h : Near f m ε) (n : Q2) : Near f n (ε + (m.add (n.smul (-1))).sup) := fun x y hx hy => by
  have := (m.add (n.smul (-1))).le_sup hx hy
  rw [Q2.eval_add, Q2.eval_smul] at this
  have e : f x y - n.eval x y = (f x y - m.eval x y) + (m.eval x y + -1 * n.eval x y) := by ring
  rw [e]; exact (abs_add_le _ _).trans (add_le_add (h x y hx hy) this)
theorem range (h : Near f m ε) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : m.b - m.l1 - m.l2 - ε ≤ f x y ∧ f x y ≤ m.b + m.l1 + m.l2 + ε := by
  have a := abs_le.1 (h x y hx hy); have b := m.low hx hy
  constructor <;> linarith

/-- **Quotient**: `G` is a guess of `f / g`, checked by `G g ≈ f`. -/
theorem quot (h : Near f m ε) (h' : Near g n η) (G : Q2) {e c δ : ℝ} (hc : 0 < c) (hlow : c ≤ n.b - n.l1 - n.l2 - η)
    (he : (G.cut n + G.sup * η) + ε + ((G.mul n).add (m.smul (-1))).sup ≤ e) (hδ : e ≤ δ * c) : Near (fun x y => f x y / g x y) G δ := fun x y hx hy => by
  have gc : c ≤ g x y := hlow.trans (h'.range hx hy).1
  have g0 : 0 < g x y := hc.trans_le gc
  have a := (((Near.refl G).mul h').add (h.smul (-1))) x y hx hy
  have b := ((G.mul n).add (m.smul (-1))).le_sup hx hy
  have k : |G.eval x y * g x y - f x y| ≤ e := by
    have e1 : G.eval x y * g x y - f x y = (G.eval x y * g x y + -1 * f x y - ((G.mul n).add (m.smul (-1))).eval x y) + ((G.mul n).add (m.smul (-1))).eval x y := by ring
    rw [e1]
    refine (abs_add_le _ _).trans ((add_le_add a b).trans ?_)
    simp only [abs_neg, abs_one, one_mul, zero_mul, zero_add]; linarith
  have e2 : f x y / g x y - G.eval x y = -(G.eval x y * g x y - f x y) / g x y := by field_simp; ring
  rw [e2, abs_div, abs_neg, abs_of_pos g0, div_le_iff₀ g0]
  have d0 : 0 ≤ δ := by
    by_contra hd; have := mul_neg_of_neg_of_pos (not_le.1 hd) hc; linarith [abs_nonneg (G.eval x y * g x y - f x y)]
  exact k.trans (hδ.trans (mul_le_mul_of_nonneg_left gc d0))

/-- **Square root**: `G` is a guess, checked by `G² ≈ f`. -/
theorem sqrt (h : Near f m ε) (G : Q2) {e c c' δ : ℝ} (hc : 0 < c) (hG : c ≤ G.b - G.l1 - G.l2) (hc' : 0 ≤ c') (hf : c' ^ 2 ≤ m.b - m.l1 - m.l2 - ε)
    (he : G.cut G + ε + ((G.mul G).add (m.smul (-1))).sup ≤ e) (hδ : e ≤ δ * (c + c')) : Near (fun x y => √(f x y)) G δ := fun x y hx hy => by
  have f1 := hf.trans (h.range hx hy).1
  have s1 : c' ≤ √(f x y) := Real.le_sqrt_of_sq_le f1
  have f0 : 0 ≤ f x y := (sq_nonneg _).trans f1
  have g1 : c ≤ G.eval x y := hG.trans (G.low hx hy).1
  have a := (((Near.refl G).mul (Near.refl G)).add (h.smul (-1))) x y hx hy
  have b := ((G.mul G).add (m.smul (-1))).le_sup hx hy
  have k : |G.eval x y * G.eval x y - f x y| ≤ e := by
    have e1 : G.eval x y * G.eval x y - f x y = (G.eval x y * G.eval x y + -1 * f x y - ((G.mul G).add (m.smul (-1))).eval x y) + ((G.mul G).add (m.smul (-1))).eval x y := by ring
    rw [e1]
    refine (abs_add_le _ _).trans ((add_le_add a b).trans ?_)
    simp only [abs_neg, abs_one, one_mul, zero_mul, mul_zero, zero_add, add_zero]; linarith
  have p : 0 < √(f x y) + G.eval x y := by linarith
  have e2 : (√(f x y) - G.eval x y) * (√(f x y) + G.eval x y) = -(G.eval x y * G.eval x y - f x y) := by
    have := Real.mul_self_sqrt f0; linear_combination this
  have d0 : 0 ≤ δ := by
    by_contra hd; have := mul_neg_of_neg_of_pos (not_le.1 hd) (show 0 < c + c' by linarith); linarith [abs_nonneg (G.eval x y * G.eval x y - f x y)]
  have e3 : |√(f x y) - G.eval x y| * (√(f x y) + G.eval x y) ≤ δ * (√(f x y) + G.eval x y) := by
    rw [← abs_of_pos p, ← abs_mul, e2, abs_neg, abs_of_pos p]
    exact k.trans (hδ.trans (mul_le_mul_of_nonneg_left (by linarith) d0))
  exact le_of_mul_le_mul_right e3 p

/-- the model of `cos (u + P)`, `P` without constant term; `c`, `s` approximate `cos u`, `sin u` -/
def cosQ (c s : ℝ) (P : Q2) : Q2 := ((Q2.const c).add (P.smul (-s))).add ((P.mul P).smul (-c / 2))

/-- **Cosine** of an angle with a model. -/
theorem cos {u c s τ p : ℝ} (hτ : |c - Real.cos u| + |s - Real.sin u| ≤ τ) {P : Q2} (hP : Near f P η) (hb : P.b = 0) (hp : P.l1 + P.l2 ≤ p) (hp1 : p ≤ 1) :
    Near (fun x y => Real.cos (u + f x y)) (cosQ c s P) (η + τ + |s| * (p ^ 3 / 6) + (|c| + |s|) * (p ^ 4 * (5 / 96)) + |c| / 2 * P.cut P) := fun x y hx hy => by
  obtain ⟨t, ht⟩ : ∃ t, t = P.eval x y := ⟨_, rfl⟩
  have tp : |t| ≤ p := by
    have := P.le_sup hx hy; rw [Q2.sup, hb, abs_zero, zero_add, ← ht] at this; exact this.trans hp
  have p0 : 0 ≤ p := (abs_nonneg _).trans tp
  have a1 : |Real.cos (u + f x y) - Real.cos (u + t)| ≤ η := by
    refine (Real.abs_cos_sub_cos_le _ _).trans ?_
    rw [show u + f x y - (u + t) = f x y - t by ring, ht]; exact hP x y hx hy
  have a2 := cos_round (Δ := t) hτ
  have c4 : |t| ^ 4 ≤ p ^ 4 := pow_le_pow_left₀ (abs_nonneg _) tp 4
  have c5 : |t| ^ 5 ≤ |t| ^ 4 := pow_le_pow_of_le_one (abs_nonneg _) (tp.trans hp1) (by norm_num)
  have c0 : 0 ≤ |t| ^ 4 := by positivity
  have a3 : |c * (Real.cos t - (1 - t ^ 2 / 2))| ≤ |c| * (p ^ 4 * (5 / 96)) :=
    mul_leB le_rfl ((Real.cos_bound (tp.trans hp1)).trans (by linarith))
  have a4 : |s * (Real.sin t - (t - t ^ 3 / 6))| ≤ |s| * (p ^ 4 * (5 / 96)) :=
    mul_leB le_rfl ((Real.sin_bound (tp.trans hp1)).trans (by linarith))
  have a5 : |s * (t ^ 3 / 6)| ≤ |s| * (p ^ 3 / 6) := by
    refine mul_leB le_rfl ?_
    have e6 : |t ^ 3 / 6| = |t| ^ 3 / 6 := by rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    rw [e6]; linarith [pow_le_pow_left₀ (abs_nonneg _) tp 3]
  have a6 : |c / 2 * (P.eval x y * P.eval x y - (P.mul P).eval x y)| ≤ |c| / 2 * P.cut P :=
    mul_leB (by rw [abs_div, abs_two]) (P.mul_cut P hx hy)
  have e : (cosQ c s P).eval x y = c + -s * t + -c / 2 * (P.mul P).eval x y := by
    rw [cosQ, Q2.eval_add, Q2.eval_add, Q2.eval_smul, Q2.eval_smul, Q2.eval_const, ← ht]
  rw [e]
  rw [← ht] at a6
  rw [abs_le] at a1 a2 a3 a4 a5 a6 ⊢
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2, a6.1, a6.2]

/-- **Sine** of an angle with a model. -/
theorem sin {u c s τ p : ℝ} (hτ : |c - Real.cos u| + |s - Real.sin u| ≤ τ) {P : Q2} (hP : Near f P η) (hb : P.b = 0) (hp : P.l1 + P.l2 ≤ p) (hp1 : p ≤ 1) :
    Near (fun x y => Real.sin (u + f x y)) (cosQ s (-c) P) (η + τ + |c| * (p ^ 3 / 6) + (|s| + |c|) * (p ^ 4 * (5 / 96)) + |s| / 2 * P.cut P) := by
  have h := cos (u := u - Real.pi / 2) (c := s) (s := -c) (τ := τ) (by
    rw [Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, show -c - -Real.cos u = -(c - Real.cos u) by ring, abs_neg]; linarith) hP hb hp hp1
  rw [abs_neg] at h
  intro x y hx hy
  have := h x y hx hy
  beta_reduce at this
  rwa [show u - Real.pi / 2 + f x y = (u + f x y) - Real.pi / 2 by ring, Real.cos_sub_pi_div_two] at this
end Near

/-! ### Polar angle -/

/-- the polar angle of `c` within a half turn of `m` -/
def lift (m : ℝ) (c : PQ) : ℝ := m + Complex.arg (⟨c.1 * Real.cos m + √3 * c.2 * Real.sin m, √3 * c.2 * Real.cos m - c.1 * Real.sin m⟩ : ℂ)

theorem measurable_lift (m : ℝ) : Measurable (lift m) := by
  have h : Measurable fun c : PQ => (⟨c.1 * Real.cos m + √3 * c.2 * Real.sin m, √3 * c.2 * Real.cos m - c.1 * Real.sin m⟩ : ℂ) := by
    refine Complex.measurableEquivRealProd.symm.measurable.comp (Measurable.prodMk ?_ ?_) <;> fun_prop
  exact (Complex.measurable_arg.comp h).const_add m

theorem lift_range (m : ℝ) (c : PQ) : |lift m c - m| ≤ Real.pi := by
  rw [lift, add_sub_cancel_left]; exact Complex.abs_arg_le_pi _

theorem lift_spec (m : ℝ) (c : PQ) : c = circ √(nsq c) (lift m c) := by
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have h30 : √3 ≠ (0 : ℝ) := by positivity
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = ⟨c.1 * Real.cos m + √3 * c.2 * Real.sin m, √3 * c.2 * Real.cos m - c.1 * Real.sin m⟩ := ⟨_, rfl⟩
  have re : w.re = c.1 * Real.cos m + √3 * c.2 * Real.sin m := by rw [hw]
  have im : w.im = √3 * c.2 * Real.cos m - c.1 * Real.sin m := by rw [hw]
  have hn : ‖w‖ = √(nsq c) := by
    rw [Complex.norm_def, Complex.normSq_apply, re, im]
    congr 1; unfold nsq
    linear_combination (c.1 ^ 2 + √3 ^ 2 * c.2 ^ 2) * Real.sin_sq_add_cos_sq m + c.2 ^ 2 * h3
  have p1 : ‖w‖ * Real.cos w.arg = w.re := Complex.norm_mul_cos_arg w
  have p2 : ‖w‖ * Real.sin w.arg = w.im := Complex.norm_mul_sin_arg w
  have hl : lift m c = m + w.arg := by rw [lift, hw]
  rw [re] at p1; rw [im] at p2
  rw [hl, ← hn]
  refine Prod.ext ?_ ?_
  · simp only [circ]; rw [Real.cos_add]
    linear_combination -Real.cos m * p1 + Real.sin m * p2 - c.1 * Real.sin_sq_add_cos_sq m
  · simp only [circ]; rw [Real.sin_add, eq_div_iff h30]
    linear_combination -Real.sin m * p1 - Real.cos m * p2 - √3 * c.2 * Real.sin_sq_add_cos_sq m

/-- **The angle from a model** `ψ`: checked by the cross product `N` and the dot product `D` with the direction `ψ`. -/
theorem lift_near {m ψ e X Y : ℝ} {c : PQ} (hX : X = c.1) (hY : Y = √3 * c.2) (hD : 0 < X * Real.cos ψ + Y * Real.sin ψ)
    (hN : |Y * Real.cos ψ - X * Real.sin ψ| ≤ e * (X * Real.cos ψ + Y * Real.sin ψ)) (hm : |ψ - m| + e < Real.pi) : |lift m c - ψ| ≤ e := by
  have hpi := Real.pi_pos
  have h3 : √3 ≠ (0 : ℝ) := by positivity
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = lift m c := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = √(nsq c) := ⟨_, rfl⟩
  have sp := lift_spec m c
  rw [← hΦ, ← hρ] at sp
  have X' : X = ρ * Real.cos Φ := by rw [hX, sp]; rfl
  have Y' : Y = ρ * Real.sin Φ := by
    rw [hY, sp]; change √3 * (ρ * Real.sin Φ / √3) = _; field_simp
  have eD : X * Real.cos ψ + Y * Real.sin ψ = ρ * Real.cos (Φ - ψ) := by rw [X', Y', Real.cos_sub]; ring
  have eN : Y * Real.cos ψ - X * Real.sin ψ = ρ * Real.sin (Φ - ψ) := by rw [X', Y', Real.sin_sub]; ring
  rw [eD] at hD hN; rw [eN] at hN
  have ρ0 : 0 ≤ ρ := hρ ▸ Real.sqrt_nonneg _
  have ρ1 : 0 < ρ := lt_of_le_of_ne ρ0 fun h => by rw [← h] at hD; simp at hD
  have e0 : 0 ≤ e := by
    by_contra h; have := mul_neg_of_neg_of_pos (not_le.1 h) hD; linarith [abs_nonneg (ρ * Real.sin (Φ - ψ))]
  have core : ∀ t : ℝ, |t| ≤ Real.pi → Real.cos t = Real.cos (Φ - ψ) → Real.sin t = Real.sin (Φ - ψ) → |t| ≤ e := fun t ht hc hs => by
    have c0 : 0 < Real.cos t := by rw [hc]; exact pos_of_mul_pos_right hD ρ0
    have t1 : |t| < Real.pi / 2 := by
      by_contra h
      have := Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 h) (by linarith)
      rw [Real.cos_abs] at this; linarith
    have t2 : |t| ≤ Real.tan |t| := Real.le_tan (abs_nonneg _) t1
    rw [Real.tan_eq_sin_div_cos, Real.cos_abs, le_div_iff₀ c0] at t2
    have t3 : Real.sin |t| ≤ |Real.sin t| := by
      rcases abs_cases t with h | h <;> rw [h.1]
      · exact le_abs_self _
      · rw [Real.sin_neg]; exact neg_le_abs _
    have t4 : |Real.sin t| ≤ e * Real.cos t := by
      rw [hs, hc]
      rw [abs_mul, abs_of_pos ρ1] at hN
      refine le_of_mul_le_mul_left (hN.trans_eq (by ring)) ρ1
    exact le_of_mul_le_mul_right (t2.trans (t3.trans t4)) c0
  have rg := lift_range m c
  rw [← hΦ] at rg ⊢
  have rg := abs_le.1 rg
  have hm' := abs_lt.1 (show |ψ - m| < Real.pi - e by linarith)
  rcases lt_or_ge Real.pi (Φ - ψ) with h | h
  · exfalso
    have := core (Φ - ψ - 2 * Real.pi) (by rw [abs_le]; constructor <;> linarith) (Real.cos_sub_two_pi _) (Real.sin_sub_two_pi _)
    linarith [(abs_le.1 this).1]
  rcases lt_or_ge (Φ - ψ) (-Real.pi) with h' | h'
  · exfalso
    have := core (Φ - ψ + 2 * Real.pi) (by rw [abs_le]; constructor <;> linarith) (Real.cos_add_two_pi _) (Real.sin_add_two_pi _)
    linarith [(abs_le.1 this).2]
  exact core _ (abs_le.2 ⟨h', h⟩) rfl rfl

end SigmaFifteen.Model
