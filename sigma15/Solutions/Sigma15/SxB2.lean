import Solutions.Sigma15.SxB1
/-!
# Tests with machine integers: rounding of `U`, `V`, `T`, `G`
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Sx
open SigmaFifteen.Num SigmaFifteen.Num.Pol

theorem fln {N u t : ℤ} (hN : 0 < N) (h : t = -u) : |N * -(u / N) + -t| ≤ N := by
  have := fl1 hN (rfl : u = u); rw [← abs_neg]; rwa [h, show -(N * -(u / N) + - -u) = N * (u / N) + -u by ring]
theorem fls {N u w t : ℤ} (hN : 0 < N) (h : t = u - w) : |N * (u / N - w / N) + -t| ≤ 2 * N := by
  have a := abs_le.1 (fl1 hN (rfl : u = u)); have b := abs_le.1 (fl1 hN (rfl : w = w))
  rw [abs_le]; constructor <;> linarith
theorem v_cs (c s : I B28) (a b : I BT) : (cs c s a b).v = (c.v * a.v + s.v * b.v) / 2 ^ 16 := by simp only [cs, I.v_wk, I.v_shr, I.v_add, I.v_mul]
theorem v_lj (x j : I BL) (a b : I BT) : (lj x j a b).v = -((x.v * a.v + j.v * b.v) / 2 ^ 15) := by simp only [lj, I.v_wk, I.v_neg, I.v_shr, I.v_add, I.v_mul]

variable (B : Bx) (D : Dk) (c s : I B28)
theorem uP_n1 : (((uP B D c s).pol.smul (2 ^ 16)).add (-(pU D.X.v D.J.v c.v s.v B.X.pol B.Y.pol))).n1 ≤ 7 * 2 ^ 16 := by
  have hN : (0 : ℤ) < 2 ^ 16 := by norm_num
  simp only [pU, cst_mul]
  simp only [n1, s1, s2, Pol.add, Pol.smul, neg_def, cst, P10.pol, P6.pol, uP, I.v_wk, I.v_neg, I.v_add, I.v_shr, I.v_mul, I.v_sub, v_cs, I.v_zero]
  have k0 := fl2 (u := c.v * (D.X.v - B.X.a.v)) (w := s.v * (D.J.v - B.Y.a.v)) (t := c.v * (D.X.v + -B.X.a.v) + s.v * (D.J.v + -B.Y.a.v)) hN (by ring)
  have k : ∀ a b : ℤ, |2 ^ 16 * -((c.v * a + s.v * b) / 2 ^ 16) + -(c.v * (0 + -a) + s.v * (0 + -b))| ≤ 2 ^ 16 := fun a b => fln hN (by ring)
  have k1 := k B.X.b.v B.Y.b.v; have k2 := k B.X.c.v B.Y.c.v; have k3 := k B.X.d.v B.Y.d.v; have k4 := k B.X.e.v B.Y.e.v; have k5 := k B.X.f.v B.Y.f.v
  norm_num at k0 k1 k2 k3 k4 k5 ⊢
  linarith
theorem vP_n1 : (((vP B D c s).pol.smul (2 ^ 16)).add (-(pV D.X.v D.J.v c.v s.v B.X.pol B.Y.pol))).n1 ≤ 7 * 2 ^ 16 := by
  have hN : (0 : ℤ) < 2 ^ 16 := by norm_num
  simp only [pV, neg_cst, cst_mul]
  simp only [n1, s1, s2, Pol.add, Pol.smul, neg_def, cst, P10.pol, P6.pol, vP, I.v_wk, I.v_neg, I.v_shr, I.v_mul, I.v_sub, v_cs, I.v_zero]
  have k0 := fls (u := c.v * (D.J.v - B.Y.a.v)) (w := s.v * (D.X.v - B.X.a.v)) (t := c.v * (D.J.v + -B.Y.a.v) + -s.v * (D.X.v + -B.X.a.v)) hN (by ring)
  have k : ∀ a b : ℤ, |2 ^ 16 * ((-c.v * a + s.v * b) / 2 ^ 16) + -(c.v * (0 + -a) + -s.v * (0 + -b))| ≤ 2 ^ 16 := fun a b => fl1 hN (by ring)
  have k1 := k B.Y.b.v B.X.b.v; have k2 := k B.Y.c.v B.X.c.v; have k3 := k B.Y.d.v B.X.d.v; have k4 := k B.Y.e.v B.X.e.v; have k5 := k B.Y.f.v B.X.f.v
  norm_num at k0 k1 k2 k3 k4 k5 ⊢
  linarith
/-- the constant coefficient -/
theorem vP_b : |2 ^ 16 * (vP B D c s).a.v - (pV D.X.v D.J.v c.v s.v B.X.pol B.Y.pol).b| ≤ 2 * 2 ^ 16 := by
  have hN : (0 : ℤ) < 2 ^ 16 := by norm_num
  have k0 := fls (u := c.v * (D.J.v - B.Y.a.v)) (w := s.v * (D.X.v - B.X.a.v)) (t := c.v * (D.J.v + -B.Y.a.v) + -s.v * (D.X.v + -B.X.a.v)) hN (by ring)
  simp only [pV, neg_cst, cst_mul]
  simpa only [Pol.add, Pol.smul, neg_def, cst, P6.pol, vP, I.v_wk, I.v_shr, I.v_mul, I.v_sub, sub_eq_add_neg] using k0

/-- `|l|² - 2 y·l` at scale `2 ^ 55` -/
def tE (N X J : ℤ) (Px Py : Pol) : Pol := (cst (N * 2 ^ 55)).add (-((Px.smul X).add (Py.smul J)))
variable {D} in
theorem tB_n1 {N : ℤ} (hN' : D.N.v = N * 2 ^ 40) : (((tB B D).pol.smul (2 ^ 15)).add (-(tE N D.X.v D.J.v B.X.pol B.Y.pol))).n1 ≤ 7 * 2 ^ 15 := by
  have hN : (0 : ℤ) < 2 ^ 15 := by norm_num
  simp only [n1, s1, s2, tE, Pol.add, Pol.smul, neg_def, cst, P10.pol, P6.pol, tB, I.v_wk, I.v_add, I.v_shr, I.v_mul, I.v_sub, v_lj, I.v_zero, hN']
  have k0 := fl2 (u := D.X.v * B.X.a.v) (w := D.J.v * B.Y.a.v) (t := D.X.v * B.X.a.v + D.J.v * B.Y.a.v) hN rfl
  rw [← abs_neg, show -(2 ^ 15 * (D.X.v * B.X.a.v / 2 ^ 15 + D.J.v * B.Y.a.v / 2 ^ 15) + -(D.X.v * B.X.a.v + D.J.v * B.Y.a.v)) =
    2 ^ 15 * (N * 2 ^ 40 - (D.X.v * B.X.a.v / 2 ^ 15 + D.J.v * B.Y.a.v / 2 ^ 15)) + -(N * 2 ^ 55 + -(D.X.v * B.X.a.v + D.J.v * B.Y.a.v)) by ring] at k0
  have k : ∀ a b : ℤ, |2 ^ 15 * -((D.X.v * a + D.J.v * b) / 2 ^ 15) + -(0 + -(D.X.v * a + D.J.v * b))| ≤ 2 ^ 15 := fun a b => fln hN (by ring)
  have k1 := k B.X.b.v B.Y.b.v; have k2 := k B.X.c.v B.Y.c.v; have k3 := k B.X.d.v B.Y.d.v; have k4 := k B.X.e.v B.Y.e.v; have k5 := k B.X.f.v B.Y.f.v
  norm_num at k0 k1 k2 k3 k4 k5 ⊢
  linarith

/-- the cell in integers -/
structure CeV (C : Ce) (rc rho : ℤ) : Prop where
  R : C.R.pol = pR rc rho
  s0 : C.s0.v = rc * rc / 2 ^ 16
  s1 : C.s1.v = 2 * (rc * rho) / 2 ^ 16
  s2 : C.s2.v = rho * rho / 2 ^ 16
variable {C : Ce} {rc rho : ℤ} (hC : CeV C rc rho)
include hC
theorem r2P_n1 : (((r2P C).pol.smul (2 ^ 16)).add (-((pR rc rho).mul (pR rc rho)))).n1 ≤ 3 * 2 ^ 16 := by
  have hN : (0 : ℤ) < 2 ^ 16 := by norm_num
  simp only [n1, s1, s2, Pol.add, Pol.smul, neg_def, Pol.mul, pR, P10.pol, r2P, I.v_zero, hC.s0, hC.s1, hC.s2]
  have k0 := fl1 (u := rc * rc) (t := rc * rc) hN rfl
  have k1 := fl1 (u := 2 * (rc * rho)) (t := rc * rho + rho * rc) hN (by ring)
  have k2 := fl1 (u := rho * rho) (t := rho * rho) hN rfl
  norm_num at k0 k1 k2 ⊢
  linarith

omit hC in
/-- the sum of absolute coefficients along an identity -/
theorem n1_lin2 {P A A' : Pol} {a a' m m' : ℤ} (e : P = (A.smul a).add (A'.smul a')) (h : A.n1 ≤ m) (h' : A'.n1 ≤ m') : P.n1 ≤ |a| * m + |a'| * m' := by
  rw [e]; refine (n1_add _ _).trans ?_
  rw [n1_smul, n1_smul]; exact add_le_add (mul_le_mul_of_nonneg_left h (abs_nonneg _)) (mul_le_mul_of_nonneg_left h' (abs_nonneg _))

variable {B D} {Px Py : Pol} {X J N : ℤ} (hBx : B.X.pol = Px) (hBy : B.Y.pol = Py) (hX : D.X.v = X) (hJ : D.J.v = J) (hN : D.N.v = N * 2 ^ 40)
include hBx hBy hX hJ hN
theorem tr_n1 : ((((tB B D).add (r2P C)).pol.smul (2 ^ 100)).add (-(pT X J N rc rho Px Py))).n1 ≤ 10 * 2 ^ 100 := by
  subst hBx hBy hX hJ
  refine (n1_lin2 (a := 2 ^ 85) (a' := 2 ^ 84) ?_ (tB_n1 B hN) (r2P_n1 hC)).trans (by norm_num)
  rw [pol_add, pT, tE, cst_mul, cst_mul]
  generalize (tB B D).pol = P; generalize (r2P C).pol = Q; generalize (pR rc rho).mul (pR rc rho) = R; generalize B.X.pol = Y; generalize B.Y.pol = Z
  simp only [Pol.add, Pol.smul, neg_def, cst, Pol.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
theorem ts_n1 : ((((tB B D).sub (r2P C)).pol.smul (2 ^ 16)).add (-(nT rc rho X J N Px Py))).n1 ≤ 10 * 2 ^ 16 := by
  subst hBx hBy hX hJ
  refine (n1_lin2 (a := 2) (a' := -1) ?_ (tB_n1 B hN) (r2P_n1 hC)).trans (by norm_num)
  rw [pol_sub, nT, tE, cst_mul, cst_mul]
  generalize (tB B D).pol = P; generalize (r2P C).pol = Q; generalize (pR rc rho).mul (pR rc rho) = R; generalize B.X.pol = Y; generalize B.Y.pol = Z
  simp only [Pol.add, Pol.smul, neg_def, cst, Pol.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
end SigmaFifteen.Sx
