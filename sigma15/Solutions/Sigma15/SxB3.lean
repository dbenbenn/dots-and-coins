import Solutions.Sigma15.SxB2
/-!
# Tests with machine integers: the polynomial `G` against the exact one
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Sx
open SigmaFifteen.Num SigmaFifteen.Num.Pol

theorem n1_lin3 {P A A' A'' : Pol} {a a' a'' m m' m'' : ℤ} (e : P = ((A.smul a).add (A'.smul a')).add (A''.smul a'')) (h : A.n1 ≤ m) (h' : A'.n1 ≤ m') (h'' : A''.n1 ≤ m'') :
    P.n1 ≤ |a| * m + |a'| * m' + |a''| * m'' := by
  rw [e]; refine (n1_add _ _).trans (add_le_add (n1_lin2 rfl h h') ?_)
  rw [n1_smul]; exact mul_le_mul_of_nonneg_left h'' (abs_nonneg _)
theorem n1_mul_le {P Q : Pol} {p q : ℤ} (h : P.n1 ≤ p) (h' : Q.n1 ≤ q) : (P.mul Q).n1 ≤ p * q :=
  (n1_mul P Q).trans (mul_le_mul h h' (n1_nonneg _) ((n1_nonneg _).trans h))

/-- the rounding in `gP`: `T, U, V, UT, X, Y` machine polynomials, `T', U', V'` the exact ones -/
theorem gP_alg {T T' U U' V V' θ R UT X Y : Pol} (hT : ((T.smul (2 ^ 100)).add (-T')).n1 ≤ 10 * 2 ^ 100) (hU : ((U.smul (2 ^ 16)).add (-U')).n1 ≤ 7 * 2 ^ 16)
    (hV : ((V.smul (2 ^ 16)).add (-V')).n1 ≤ 7 * 2 ^ 16) (hθ : θ.n1 ≤ 2 ^ 29) (hR : R.n1 ≤ 60 * 2 ^ 28) (h1 : ((UT.smul (2 ^ 28)).add (-(U.mul θ))).n1 ≤ 22 * 2 ^ 28)
    (h2 : ((X.smul (2 ^ 28)).add (-(((V.add V).add (-UT)).mul θ))).n1 ≤ 22 * 2 ^ 28) (h3 : ((Y.smul (2 ^ 28)).add (-(((U.add U).add X).mul R))).n1 ≤ 22 * 2 ^ 28) :
    (((T.add Y).smul (2 ^ 100)).add (-(T'.add (R.mul (pW θ U' V'))))).n1 ≤ 8192 * 2 ^ 100 := by
  have i1 : ((((V.add V).add (-UT)).smul (2 ^ 44)).add ((-(V'.smul (2 ^ 29))).add (θ.mul U'))).n1 ≤ 50 * 2 ^ 44 := by
    refine (n1_lin3 (a := 2 ^ 29) (a' := -2 ^ 16) (a'' := -1) ?_ hV h1 (n1_mul_le hθ hU)).trans (by norm_num)
    simp only [Pol.add, Pol.smul, neg_def, Pol.mul, Pol.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have i2 : ((((U.add U).add X).smul (2 ^ 72)).add (-(pW θ U' V'))).n1 ≤ 136 * 2 ^ 72 := by
    refine (n1_lin3 (a := 2 ^ 57) (a' := 2 ^ 44) (a'' := 1) ?_ hU h2 (n1_mul_le hθ i1)).trans (by norm_num)
    simp only [pW, Pol.add, Pol.smul, neg_def, Pol.mul, Pol.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  generalize pW θ U' V' = W at *
  refine (n1_lin3 (a := 1) (a' := 2 ^ 72) (a'' := 1) ?_ hT h3 (n1_mul_le hR i2)).trans (by norm_num)
  simp only [Pol.add, Pol.smul, neg_def, Pol.mul, Pol.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem gP_n1 {C : Ce} {rc rho : ℤ} (hC : CeV C rc rho) (hR : (pR rc rho).n1 ≤ 60 * 2 ^ 28) {B : Bx} {D : Dk} {c s : I B28} {Px Py : Pol} {X J N c' s' : ℤ}
    (hBx : B.X.pol = Px) (hBy : B.Y.pol = Py) (hX : D.X.v = X) (hJ : D.J.v = J) (hN : D.N.v = N * 2 ^ 40) (hc : c.v = c') (hs : s.v = s') {t : L4 BT} {Θ : Pol} (ht : t.pol = Θ) (hθ : Θ.n1 ≤ 2 ^ 29) :
    (((gP C ((tB B D).add (r2P C)) (uP B D c s) (vP B D c s) t).pol.smul (2 ^ 100)).add (-(pG rc rho (pT X J N rc rho Px Py) Θ (pU X J c' s' Px Py) (pV X J c' s' Px Py)))).n1 ≤ 8192 * 2 ^ 100 := by
  have hT := tr_n1 hC hBx hBy hX hJ hN
  subst hBx hBy hX hJ hc hs ht
  unfold gP
  simp only
  rw [pol_wk, pol_add, pG]
  have h1 := mulL_n1 72000000000000 216000000000000 (uP B D c s) t (by decide) (by decide)
  have h2 := mulL_n1 252000000000000 756000000000000 (((vP B D c s).add (vP B D c s)).sub ((uP B D c s).mulL 72000000000000 216000000000000 t)) t (by decide) (by decide)
  have h3 := mulL_n1 67000000000000000 201000000000000000 (((uP B D c s).add (uP B D c s)).add
    ((((vP B D c s).add (vP B D c s)).sub ((uP B D c s).mulL 72000000000000 216000000000000 t)).mulL 252000000000000 756000000000000 t)) C.R (by decide) (by decide)
  rw [pol_sub, pol_add] at h2
  rw [pol_add, pol_add, hC.R] at h3
  exact gP_alg hT (uP_n1 B D c s) (vP_n1 B D c s) hθ hR h1 h2 h3
end SigmaFifteen.Sx
