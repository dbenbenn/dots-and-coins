import Solutions.Sigma15.SxSpec
/-!
# Tests with machine integers: values of the polynomials
The integer polynomial (`Num.Pol`) of a machine polynomial, and the rounding of a product.
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Sx
open SigmaFifteen.Num SigmaFifteen.Num.Pol

def L4.pol {B : ℕ} (l : L4 B) : Pol := ⟨l.a.v, l.x.v, l.y.v, l.z.v, 0, 0, 0, 0, 0, 0⟩
def P10.pol {A : ℕ} (p : P10 A) : Pol := ⟨p.a.v, p.x.v, p.y.v, p.z.v, p.xx.v, p.xy.v, p.yy.v, p.xz.v, p.yz.v, p.zz.v⟩
def P6.pol (p : P6) : Pol := ⟨p.a.v, p.b.v, p.c.v, 0, p.d.v, p.e.v, p.f.v, 0, 0, 0⟩

theorem v_add2 {A M : ℕ} (C : ℕ) (a b : I A) (h) : (add2 (M := M) C a b h).v = a.v + b.v := by rw [add2, I.v_wk, I.v_add]
theorem v_add3 {A : ℕ} (C : ℕ) (a b c : I A) (h) : (add3 C a b c h).v = a.v + b.v + c.v := by rw [add3, I.v_wk, I.v_add, I.v_add]

theorem pol_add {A B : ℕ} (p : P10 A) (q : P10 B) (h) : (p.add q h).pol = p.pol.add q.pol := by simp only [P10.pol, P10.add, Pol.add, I.v_add]
theorem pol_sub {A B : ℕ} (p : P10 A) (q : P10 B) (h) : (p.sub q h).pol = p.pol.add (-q.pol) := by simp only [P10.pol, P10.sub, Pol.add, neg_def, I.v_sub, sub_eq_add_neg]
theorem pol_wk {A : ℕ} (C : ℕ) (p : P10 A) (h) : (p.wk C h).pol = p.pol := rfl

theorem fl1 {N u t : ℤ} (hN : 0 < N) (h : t = u) : |N * (u / N) + -t| ≤ N := by
  have a := Int.emod_nonneg u hN.ne'; have b := Int.emod_lt_of_pos u hN; have e := Int.emod_add_mul_ediv u N
  rw [abs_le]; constructor <;> linarith
theorem fl2 {N u w t : ℤ} (hN : 0 < N) (h : t = u + w) : |N * (u / N + w / N) + -t| ≤ 2 * N := by
  have a := abs_le.1 (fl1 hN (rfl : u = u)); have b := abs_le.1 (fl1 hN (rfl : w = w))
  rw [abs_le]; constructor <;> linarith
theorem fl3 {N u w x t : ℤ} (hN : 0 < N) (h : t = u + w + x) : |N * (u / N + w / N + x / N) + -t| ≤ 3 * N := by
  have a := abs_le.1 (fl1 hN (rfl : u = u)); have b := abs_le.1 (fl1 hN (rfl : w = w)); have c := abs_le.1 (fl1 hN (rfl : x = x))
  rw [abs_le]; constructor <;> linarith

/-- the rounding of a product -/
theorem mulL_n1 {A B : ℕ} (M C : ℕ) (p : P10 A) (l : L4 B) (h) (h') : (((p.mulL M C l h h').pol.smul (2 ^ 28)).add (-(p.pol.mul l.pol))).n1 ≤ 22 * 2 ^ 28 := by
  have hN : (0 : ℤ) < 2 ^ 28 := by norm_num
  simp only [n1, s1, s2, Pol.add, Pol.smul, neg_def, Pol.mul, P10.pol, L4.pol, P10.mulL, v_add2, v_add3, I.v_wk, I.v_m]
  have k0 := fl1 (t := p.a.v * l.a.v) hN rfl
  have k1 := fl2 (t := p.a.v * l.x.v + p.x.v * l.a.v) hN rfl
  have k2 := fl2 (t := p.a.v * l.y.v + p.y.v * l.a.v) hN rfl
  have k3 := fl2 (t := p.a.v * l.z.v + p.z.v * l.a.v) hN rfl
  have k4 := fl2 (u := p.x.v * l.x.v) (w := p.xx.v * l.a.v) (t := p.a.v * 0 + p.xx.v * l.a.v + p.x.v * l.x.v) hN (by ring)
  have k5 := fl3 (u := p.x.v * l.y.v) (w := p.y.v * l.x.v) (x := p.xy.v * l.a.v) (t := p.a.v * 0 + p.xy.v * l.a.v + p.x.v * l.y.v + p.y.v * l.x.v) hN (by ring)
  have k6 := fl2 (u := p.y.v * l.y.v) (w := p.yy.v * l.a.v) (t := p.a.v * 0 + p.yy.v * l.a.v + p.y.v * l.y.v) hN (by ring)
  have k7 := fl3 (u := p.x.v * l.z.v) (w := p.z.v * l.x.v) (x := p.xz.v * l.a.v) (t := p.a.v * 0 + p.xz.v * l.a.v + p.x.v * l.z.v + p.z.v * l.x.v) hN (by ring)
  have k8 := fl3 (u := p.y.v * l.z.v) (w := p.z.v * l.y.v) (x := p.yz.v * l.a.v) (t := p.a.v * 0 + p.yz.v * l.a.v + p.y.v * l.z.v + p.z.v * l.y.v) hN (by ring)
  have k9 := fl2 (u := p.z.v * l.z.v) (w := p.zz.v * l.a.v) (t := p.a.v * 0 + p.zz.v * l.a.v + p.z.v * l.z.v) hN (by ring)
  linarith

/-- the value is at most the sum of the coefficients -/
theorem ev_n1 {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) (P : Pol) : |P.ev x y z| ≤ (P.n1 : ℝ) := by
  have a1 := lin_le hx hy hz P; have a2 := quad_le hx hy hz P
  rw [ev_eq, n1]; push_cast
  exact (abs_add_three _ _ _).trans (by linarith)
theorem ev_diff {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) {P Q : Pol} {c E : ℤ} (h : ((P.smul c).add (-Q)).n1 ≤ E) : |c * P.ev x y z - Q.ev x y z| ≤ (E : ℝ) := by
  have := (ev_n1 hx hy hz ((P.smul c).add (-Q))).trans (Int.cast_le.2 h)
  rwa [ev_add, ev_smul, ev_neg, ← sub_eq_add_neg] at this

/-! ### Conversions -/
section
variable {a : ℕ} {P : Pol} (h : Rq a P) (hP : P.n1 < 2 ^ 157)
include h hP
theorem ln_eq : ln (bias a) 0 = P.b ∧ ln (bias a) 7 = P.x ∧ ln (bias a) 8 = P.y ∧ ln (bias a) 10 = P.z ∧ ln (bias a) 14 = P.xx ∧ ln (bias a) 15 = P.xy ∧
    ln (bias a) 16 = P.yy ∧ ln (bias a) 17 = P.xz ∧ ln (bias a) 18 = P.yz ∧ ln (bias a) 20 = P.zz := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := P.le_n1
  have k : ∀ (n : ℕ) (hn : n < 21) (c : ℤ), |c| ≤ P.n1 → cof (fun c => (min c (2 ^ 157) + 2 ^ 158).toNat) P n = (min c (2 ^ 157) + 2 ^ 158).toNat → ln (bias a) n = c := fun n hn c hc e => by
    rw [ln, lane_eq h hP n hn, e, lane_cast hP c hc, add_sub_cancel_right]
  exact ⟨k 0 (by norm_num) _ h0 rfl, k 7 (by norm_num) _ h1 rfl, k 8 (by norm_num) _ h2 rfl, k 10 (by norm_num) _ h3 rfl, k 14 (by norm_num) _ h4 rfl, k 15 (by norm_num) _ h5 rfl,
    k 16 (by norm_num) _ h6 rfl, k 17 (by norm_num) _ h7 rfl, k 18 (by norm_num) _ h8 rfl, k 20 (by norm_num) _ h9 rfl⟩
theorem P6_of {p : P6} (e : P6.of a = some p) : p.pol = P := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ln_eq h hP
  unfold P6.of at e
  simp only [Option.pure_def, Option.bind_eq_bind] at e
  split at e
  · next hc =>
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at e
    obtain ⟨x0, e0, x1, e1, x2, e2, x3, e3, x4, e4, x5, e5, rfl⟩ := e
    obtain ⟨c1, c2, c3, c4⟩ := hc
    simp only [P6.pol, I.of?_v e0, I.of?_v e1, I.of?_v e2, I.of?_v e3, I.of?_v e4, I.of?_v e5, h0, h1, h2, h4, h5, h6]
    rw [h3] at c1; rw [h7] at c2; rw [h8] at c3; rw [h9] at c4
    cases P; simp only at c1 c2 c3 c4 ⊢; subst c1 c2 c3 c4; rfl
  · cases e
end
theorem bd_n1 {P : Pol} (h : P.Bd (2 ^ 29)) : P.n1 < 2 ^ 157 := by
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := h
  have : P.n1 ≤ 10 * 2 ^ 29 := by unfold n1 Pol.s1 Pol.s2; linarith
  exact this.trans_lt (by norm_num)
end SigmaFifteen.Sx
