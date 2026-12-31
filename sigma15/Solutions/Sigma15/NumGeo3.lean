import Solutions.Sigma15.NumGeo1
/-!
# The polynomials of the checker: `U`, `V`, `G`
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
namespace Pol
theorem cst_mul (c : ℤ) (P : Pol) : (cst c).mul P = P.smul c := by simp [cst, mul, smul]
theorem neg_cst (c : ℤ) : -cst c = cst (-c) := by simp [cst, neg_def]
theorem add_b (P Q : Pol) : (P.add Q).b = P.b + Q.b := rfl

/-- `U`, `V` at scale `2 ^ 56`, from the coordinates `X`, `J` of the center -/
def pU (X J c s : ℤ) (Px Py : Pol) : Pol := ((cst c).mul ((cst X).add (-Px))).add ((cst s).mul ((cst J).add (-Py)))
def pV (X J c s : ℤ) (Px Py : Pol) : Pol := ((cst c).mul ((cst J).add (-Py))).add ((-cst s).mul ((cst X).add (-Px)))
/-- the distance -/
def pR (rc rho : ℤ) : Pol := ⟨rc, 0, 0, rho, 0, 0, 0, 0, 0, 0⟩
def pT (X J N rc rho : ℤ) (Px Py : Pol) : Pol :=
  ((((pR rc rho).mul (pR rc rho)).smul (2 ^ 84)).add ((cst N).smul (2 ^ 140))).add (-((((cst X).mul Px).add ((cst J).mul Py)).smul (2 ^ 85)))
def pW (θ U V : Pol) : Pol := ((U.smul (2 ^ 57)).add ((θ.mul V).smul (2 ^ 29))).add (-((θ.mul θ).mul U))
def pG (rc rho : ℤ) (T θ U V : Pol) : Pol := T.add ((pR rc rho).mul (pW θ U V))

theorem pW_zero (U V : Pol) : pW (cst 0) U V = U.smul (2 ^ 57) := by
  simp only [pW, cst_mul]
  simp [cst, mul, smul, add, neg_def]

section
variable (X J c s : ℤ) (Px Py : Pol) (x y z : ℝ)
theorem pU_ev : (pU X J c s Px Py).ev x y z = c * (X - Px.ev x y z) + s * (J - Py.ev x y z) := by
  simp only [pU, cst_mul, ev_add, ev_smul, ev_cst, ev_neg]; ring
theorem pV_ev : (pV X J c s Px Py).ev x y z = c * (J - Py.ev x y z) - s * (X - Px.ev x y z) := by
  simp only [pV, neg_cst, cst_mul, ev_add, ev_smul, ev_cst, ev_neg]; push_cast; ring
theorem pR_ev (rc rho : ℤ) : (pR rc rho).ev x y z = rc + rho * z := by simp [pR, ev]
theorem dr_lin {P Q : Pol} (h : P.s2 = 0) (h' : Q.s2 = 0) : P.dr Q x y z = 0 := by
  have k : ∀ {P : Pol}, P.s2 = 0 → P.quad x y z = 0 := fun {P} h => by
    have h4 := abs_nonneg P.xx; have h5 := abs_nonneg P.xy; have h6 := abs_nonneg P.yy; have h7 := abs_nonneg P.xz; have h8 := abs_nonneg P.yz; have h9 := abs_nonneg P.zz
    unfold s2 at h
    have e4 := abs_eq_zero.1 (show |P.xx| = 0 by linarith); have e5 := abs_eq_zero.1 (show |P.xy| = 0 by linarith); have e6 := abs_eq_zero.1 (show |P.yy| = 0 by linarith)
    have e7 := abs_eq_zero.1 (show |P.xz| = 0 by linarith); have e8 := abs_eq_zero.1 (show |P.yz| = 0 by linarith); have e9 := abs_eq_zero.1 (show |P.zz| = 0 by linarith)
    simp [quad, e4, e5, e6, e7, e8, e9]
  simp [dr, k h, k h']
theorem pR_s1 (rc rho : ℤ) : (pR rc rho).s1 = |rho| := by simp [pR, s1]
theorem pR_s2 (rc rho : ℤ) : (pR rc rho).s2 = 0 := by simp [pR, s2]
theorem pT_ev (N rc rho : ℤ) : (pT X J N rc rho Px Py).ev x y z = 2 ^ 84 * (rc + rho * z) ^ 2 + 2 ^ 140 * N - 2 ^ 85 * (X * Px.ev x y z + J * Py.ev x y z) := by
  simp only [pT, cst_mul, ev_add, ev_smul, ev_cst, ev_neg, ev_mul, pR_ev, dr_lin _ _ _ (pR_s2 rc rho) (pR_s2 rc rho)]; push_cast; ring

variable {X J c s Px Py} {M a₁ a₂ L : ℤ} (hM : 0 ≤ M) (hc : |c| ≤ M) (hs : |s| ≤ M) (h1 : Px.s1 + Py.s1 ≤ a₁) (h2 : Px.s2 + Py.s2 ≤ a₂)
include hM hc hs
omit hM in
theorem smul2 {f : Pol → ℤ} (h0 : ∀ P, 0 ≤ f P) (ha : ∀ P Q, f (P.add Q) ≤ f P + f Q) (hm : ∀ c P, f (smul c P) = |c| * f P) (P Q : Pol) :
    f ((P.smul c).add (Q.smul s)) ≤ M * (f P + f Q) := by
  refine (ha _ _).trans ?_
  rw [hm, hm, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right hc (h0 _)) (mul_le_mul_of_nonneg_right hs (h0 _))
include h1 in
theorem pU_s1 : (pU X J c s Px Py).s1 ≤ M * a₁ := by
  rw [pU, cst_mul, cst_mul]
  refine (smul2 hc hs s1_nonneg s1_add s1_smul _ _).trans (mul_le_mul_of_nonneg_left ?_ hM)
  have := s1_add (cst X) (-Px); have := s1_add (cst J) (-Py); rw [s1_cst, s1_neg] at *; linarith
include h2 in
theorem pU_s2 : (pU X J c s Px Py).s2 ≤ M * a₂ := by
  rw [pU, cst_mul, cst_mul]
  refine (smul2 hc hs s2_nonneg s2_add s2_smul _ _).trans (mul_le_mul_of_nonneg_left ?_ hM)
  have := s2_add (cst X) (-Px); have := s2_add (cst J) (-Py); rw [s2_cst, s2_neg] at *; linarith
include h1 in
theorem pV_s1 : (pV X J c s Px Py).s1 ≤ M * a₁ := by
  rw [pV, neg_cst, cst_mul, cst_mul]
  refine (smul2 hc (by rwa [abs_neg]) s1_nonneg s1_add s1_smul _ _).trans (mul_le_mul_of_nonneg_left ?_ hM)
  have := s1_add (cst X) (-Px); have := s1_add (cst J) (-Py); rw [s1_cst, s1_neg] at *; linarith
include h2 in
theorem pV_s2 : (pV X J c s Px Py).s2 ≤ M * a₂ := by
  rw [pV, neg_cst, cst_mul, cst_mul]
  refine (smul2 hc (by rwa [abs_neg]) s2_nonneg s2_add s2_smul _ _).trans (mul_le_mul_of_nonneg_left ?_ hM)
  have := s2_add (cst X) (-Px); have := s2_add (cst J) (-Py); rw [s2_cst, s2_neg] at *; linarith
theorem pU_n1 (h : |X| + Px.n1 + (|J| + Py.n1) ≤ L) : (pU X J c s Px Py).n1 ≤ M * L := by
  rw [pU, cst_mul, cst_mul]
  refine (smul2 hc hs n1_nonneg n1_add n1_smul _ _).trans (mul_le_mul_of_nonneg_left ?_ hM)
  have := n1_add (cst X) (-Px); have := n1_add (cst J) (-Py); rw [n1_cst, n1_neg] at *; linarith
theorem pV_n1 (h : |X| + Px.n1 + (|J| + Py.n1) ≤ L) : (pV X J c s Px Py).n1 ≤ M * L := by
  rw [pV, neg_cst, cst_mul, cst_mul]
  refine (smul2 hc (by rwa [abs_neg]) n1_nonneg n1_add n1_smul _ _).trans (mul_le_mul_of_nonneg_left ?_ hM)
  have := n1_add (cst X) (-Px); have := n1_add (cst J) (-Py); rw [n1_cst, n1_neg] at *; linarith
end

section
variable {θ U V : Pol} {t A B rho : ℤ} (hθ : θ.s2 = 0) (ht : θ.n1 ≤ t)
include hθ ht
/-- squares of `θ` -/
theorem th_split : |θ.b| + θ.s1 ≤ t := by unfold n1 at ht; linarith
omit hθ in
theorem thth : |(θ.mul θ).b| + (θ.mul θ).s1 + (θ.mul θ).s2 ≤ t ^ 2 := by
  have h : (θ.mul θ).n1 ≤ θ.n1 * θ.n1 := n1_mul θ θ
  have : θ.n1 * θ.n1 ≤ t * t := mul_le_mul ht ht (n1_nonneg _) ((n1_nonneg _).trans ht)
  unfold n1 at h this; linarith
/-- quadratic part of `W` -/
theorem pW_s2 (h1 : U.s1 ≤ A) (h2 : U.s2 ≤ B) (h1' : V.s1 ≤ A) (h2' : V.s2 ≤ B) {b : ℤ} (hb0 : 0 ≤ b) (hb : |U.b| ≤ A + B + b) :
    (pW θ U V).s2 ≤ 2 ^ 57 * B + 2 ^ 29 * (t * (A + B)) + t ^ 2 * (A + B + b) := by
  have q := th_split hθ ht; have qq := thth ht
  have a := s1_nonneg θ; have a0 := abs_nonneg θ.b; have b1 := s1_nonneg (θ.mul θ); have b2 := s2_nonneg (θ.mul θ); have b0 := abs_nonneg (θ.mul θ).b
  have hA := (s1_nonneg _).trans h1; have hB := (s2_nonneg _).trans h2
  have e1 := s2_mul θ V
  have e2 := s2_mul (θ.mul θ) U
  rw [hθ, zero_mul, add_zero] at e1
  have f1 : |θ.b| * V.s2 + θ.s1 * V.s1 ≤ t * (A + B) := by
    calc _ ≤ |θ.b| * (A + B) + θ.s1 * (A + B) := by gcongr <;> linarith
      _ = (|θ.b| + θ.s1) * (A + B) := by ring
      _ ≤ _ := by gcongr
  have f2 : |(θ.mul θ).b| * U.s2 + (θ.mul θ).s2 * |U.b| + (θ.mul θ).s1 * U.s1 ≤ t ^ 2 * (A + B + b) := by
    calc _ ≤ |(θ.mul θ).b| * (A + B + b) + (θ.mul θ).s2 * (A + B + b) + (θ.mul θ).s1 * (A + B + b) := by gcongr <;> linarith
      _ = (|(θ.mul θ).b| + (θ.mul θ).s1 + (θ.mul θ).s2) * (A + B + b) := by ring
      _ ≤ _ := by gcongr
  unfold pW
  refine (s2_add _ _).trans (add_le_add ((s2_add _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [s2_smul]; norm_num; exact h2
  · rw [s2_smul]; norm_num; exact e1.trans f1
  · rw [s2_neg]; exact e2.trans f2

omit ht in
theorem pW_ev (x y z : ℝ) : (pW θ U V).ev x y z = 2 ^ 57 * U.ev x y z + 2 ^ 29 * (θ.ev x y z * V.ev x y z) - θ.ev x y z ^ 2 * U.ev x y z +
    (-(2 ^ 29 * θ.dr V x y z) + (θ.mul θ).dr U x y z) := by
  simp only [pW, ev_add, ev_smul, ev_neg, ev_mul, dr_lin x y z hθ hθ]; push_cast; ring

/-- **What the packed polynomial drops** -/
theorem pG_ev {T : Pol} {rc rho : ℤ} (hrho : 0 ≤ rho) (h1 : U.s1 ≤ A) (h2 : U.s2 ≤ B) (h1' : V.s1 ≤ A) (h2' : V.s2 ≤ B) {b : ℤ} (hb0 : 0 ≤ b) (hb : |U.b| ≤ A + B + b) {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1)
    (hr : 0 ≤ (rc : ℝ) + rho * z) :
    |(pG rc rho T θ U V).ev x y z - (T.ev x y z + (rc + rho * z) * (2 ^ 57 * U.ev x y z + 2 ^ 29 * (θ.ev x y z * V.ev x y z) - θ.ev x y z ^ 2 * U.ev x y z))| ≤
      (rc + rho * z) * (2 ^ 29 * (t * B) + t ^ 2 * (A + B)) + rho * (2 ^ 57 * B + 2 ^ 29 * (t * (A + B)) + t ^ 2 * (A + B + b)) := by
  have hA := (s1_nonneg _).trans h1; have hB := (s2_nonneg _).trans h2
  have a := s1_nonneg θ; have a0 := abs_nonneg θ.b; have b1 := s1_nonneg (θ.mul θ); have b2 := s2_nonneg (θ.mul θ); have b0 := abs_nonneg (θ.mul θ).b
  have q := th_split hθ ht; have qq := thth ht
  have d1 : |θ.dr V x y z| ≤ (t * B : ℤ) := by
    refine (dr_le hx hy hz θ V).trans ?_
    have : θ.s1 * V.s2 + θ.s2 * V.s1 + θ.s2 * V.s2 ≤ t * B := by
      rw [hθ, zero_mul, zero_mul, add_zero, add_zero]; exact mul_le_mul (by linarith) h2' (s2_nonneg _) (by linarith)
    exact_mod_cast this
  have d2 : |(θ.mul θ).dr U x y z| ≤ (t ^ 2 * (A + B) : ℤ) := by
    refine (dr_le hx hy hz _ U).trans ?_
    have : (θ.mul θ).s1 * U.s2 + (θ.mul θ).s2 * U.s1 + (θ.mul θ).s2 * U.s2 ≤ t ^ 2 * (A + B) := by
      calc _ ≤ (θ.mul θ).s1 * B + (θ.mul θ).s2 * A + (θ.mul θ).s2 * B := by gcongr
        _ ≤ ((θ.mul θ).s1 + (θ.mul θ).s2) * (A + B) := by nlinarith [mul_nonneg b1 hA]
        _ ≤ _ := by gcongr; linarith
    exact_mod_cast this
  have d3 : |(pR rc rho).dr (pW θ U V) x y z| ≤ (rho * (2 ^ 57 * B + 2 ^ 29 * (t * (A + B)) + t ^ 2 * (A + B + b)) : ℤ) := by
    refine (dr_le hx hy hz _ _).trans ?_
    have := mul_le_mul_of_nonneg_left (pW_s2 hθ ht h1 h2 h1' h2' hb0 hb) hrho
    rw [pR_s1, pR_s2, abs_of_nonneg hrho, Int.cast_zero, zero_mul, zero_mul, add_zero, add_zero, ← Int.cast_mul]; exact Int.cast_le.2 this
  simp only [pG, ev_add, ev_mul, pR_ev, pW_ev hθ]
  rw [show T.ev x y z + ((rc + rho * z) * (2 ^ 57 * U.ev x y z + 2 ^ 29 * (θ.ev x y z * V.ev x y z) - θ.ev x y z ^ 2 * U.ev x y z +
    (-(2 ^ 29 * θ.dr V x y z) + (θ.mul θ).dr U x y z)) - (pR rc rho).dr (pW θ U V) x y z) - (T.ev x y z + (rc + rho * z) * (2 ^ 57 * U.ev x y z + 2 ^ 29 * (θ.ev x y z * V.ev x y z) - θ.ev x y z ^ 2 * U.ev x y z)) =
    (rc + rho * z) * (-(2 ^ 29 * θ.dr V x y z) + (θ.mul θ).dr U x y z) + -(pR rc rho).dr (pW θ U V) x y z by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg hr]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ (by exact_mod_cast d2))) hr
    rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 29)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast d1) (by norm_num)
  · rw [abs_neg]; exact_mod_cast d3

omit hθ in
/-- the size of all coefficients -/
theorem pG_n1 {T : Pol} {rc rho S R : ℤ} {L : ℤ} (hU : U.n1 ≤ L) (hV : V.n1 ≤ L) (hT : T.n1 ≤ S) (hR : |rc| + |rho| ≤ R) :
    (pG rc rho T θ U V).n1 ≤ S + R * (2 ^ 57 * L + 2 ^ 29 * (t * L) + t ^ 2 * L) := by
  have hL := (n1_nonneg _).trans hU; have ht0 := (n1_nonneg _).trans ht
  have hR' : (pR rc rho).n1 ≤ R := by rw [n1, pR_s1, pR_s2, add_zero]; exact hR
  have e1 : (θ.mul V).n1 ≤ t * L := (n1_mul _ _).trans (mul_le_mul ht hV (n1_nonneg _) ht0)
  have e2 : ((θ.mul θ).mul U).n1 ≤ t ^ 2 * L := by
    refine (n1_mul _ _).trans (mul_le_mul ((n1_mul _ _).trans ?_) hU (n1_nonneg _) (by positivity))
    rw [pow_two]; exact mul_le_mul ht ht (n1_nonneg _) ht0
  have e3 : (pW θ U V).n1 ≤ 2 ^ 57 * L + 2 ^ 29 * (t * L) + t ^ 2 * L := by
    unfold pW
    refine (n1_add _ _).trans (add_le_add ((n1_add _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [n1_smul]; norm_num; exact hU
    · rw [n1_smul]; norm_num; exact e1
    · rw [n1_neg]; exact e2
  exact (n1_add _ _).trans (add_le_add hT ((n1_mul _ _).trans (mul_le_mul hR' e3 (n1_nonneg _) ((n1_nonneg _).trans hR'))))
end
theorem pT_n1 {X J N rc rho : ℤ} {Px Py : Pol} {R L Y : ℤ} (hR : |rc| + |rho| ≤ R) (hX : |X| ≤ L) (hJ : |J| ≤ L) (h1 : Px.n1 ≤ Y) (h2 : Py.n1 ≤ Y) :
    (pT X J N rc rho Px Py).n1 ≤ 2 ^ 84 * R ^ 2 + 2 ^ 140 * |N| + 2 ^ 86 * (L * Y) := by
  have hR' : (pR rc rho).n1 ≤ R := by rw [n1, pR_s1, pR_s2, add_zero]; exact hR
  have hL := (abs_nonneg _).trans hX
  unfold pT
  refine (n1_add _ _).trans (add_le_add ((n1_add _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [n1_smul, pow_two R]; norm_num; exact (n1_mul _ _).trans (mul_le_mul hR' hR' (n1_nonneg _) ((n1_nonneg _).trans hR'))
  · rw [n1_smul, n1_cst]; norm_num
  · rw [n1_neg, n1_smul, cst_mul, cst_mul]
    have := n1_add (Px.smul X) (Py.smul J); rw [n1_smul, n1_smul] at this
    have := mul_le_mul hX h1 (n1_nonneg _) hL; have := mul_le_mul hJ h2 (n1_nonneg _) hL
    norm_num; linarith
end Pol
open Pol

/-! ### The code -/
section
variable {b : Box} {C : Cell} {X J N c s θ : ℕ} {X' J' c' s' rc rho : ℤ} {Px Py Θ : Pol}
  (hx : Rep b.Yx Px) (hy : Rep b.Yy Py) (hx' : Rep b.NYx (-Px)) (hy' : Rep b.NYy (-Py)) (hX : Rep X (cst X')) (hJ : Rep J (cst J')) (hc : Rep c (cst c')) (hs : Rep s (cst s'))
  (hR : Rq C.R (pR rc rho)) (hR2 : Rq C.R2 (((pR rc rho).mul (pR rc rho)).smul (2 ^ 84)))
include hX hJ hc hs hx' hy'
theorem gU_rep : Rq (gU b X J c s) (pU X' J' c' s' Px Py) := (((hc.q.mul (hX.q.add hx'.q)).add (hs.q.mul (hJ.q.add hy'.q))).mod).q
theorem gV_rep : Rq (gV b X J c s) (pV X' J' c' s' Px Py) := (hc.q.mul (hJ.q.add hy'.q)).mod.q.add (hs.neg.mul (hX.q.add hx'.q)).mod.q
include hx hy hR hR2
omit hx' hy' hc hs hR in
theorem gT_rep : Rq (gT b C X J N) (pT X' J' N rc rho Px Py) :=
  (hR2.add ((Rq.cst N).shl 140)).add ((((hX.q.mul hx.q).add (hJ.q.mul hy.q)).shl 85).mod.neg)
theorem gP_rep (hθ : Rq θ Θ) : Rq (gP b C X J N c s θ) (pG rc rho (pT X' J' N rc rho Px Py) Θ (pU X' J' c' s' Px Py) (pV X' J' c' s' Px Py)) := by
  have hU := gU_rep hx' hy' hX hJ hc hs; have hV := gV_rep hx' hy' hX hJ hc hs; have hT := gT_rep (N := N) hx hy hX hJ hR2
  exact (hT.add (hR.mul (((hU.shl 57).add ((hθ.mul hV).shl 29)).add ((hθ.mul hθ).mod.q.mul hU).mod.neg).mod.q)).mod.q
theorem gP0_rep : Rq (gP0 b C X J N c s) (pG rc rho (pT X' J' N rc rho Px Py) (cst 0) (pU X' J' c' s' Px Py) (pV X' J' c' s' Px Py)) := by
  have hU := gU_rep hx' hy' hX hJ hc hs; have hT := gT_rep (N := N) hx hy hX hJ hR2
  refine ((hT.add (hR.mul (hU.shl 57))).mod.q).congr ?_
  rw [pG, pW_zero]
end
end SigmaFifteen.Num
