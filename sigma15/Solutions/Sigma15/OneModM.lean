import Solutions.Sigma15.OneModP
/-!
# The affine model for boxes of directions
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
namespace SigmaFifteen.One
open SigmaFourteen OneArc
noncomputable section
attribute [local irreducible] p50 c256 c512

/-- the derivative of `dirw` -/
def dT (w : ℝ) : PQ := (-3 * w * (√(1 + 3 * w ^ 2))⁻¹ ^ 3, (√(1 + 3 * w ^ 2))⁻¹ ^ 3)

theorem q_facts {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1 / 3) : √(1 + 3 * w ^ 2) ^ 2 = 1 + 3 * w ^ 2 ∧ 1 ≤ √(1 + 3 * w ^ 2) ∧ √(1 + 3 * w ^ 2) ≤ 1.1548 := by
  refine ⟨Real.sq_sqrt (by positivity), Real.one_le_sqrt.2 (by nlinarith), Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩⟩

theorem nsq_dirw (w : ℝ) : nsq (dirw w) = 1 := by
  have h : 0 < √(1 + 3 * w ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h2 : √(1 + 3 * w ^ 2) ^ 2 = 1 + 3 * w ^ 2 := Real.sq_sqrt (by positivity)
  unfold nsq dirw; dsimp only; field_simp; rw [h2]

theorem ip_dirw_dT (w : ℝ) : ip (dirw w) (dT w) = 0 := by simp only [ip, dirw, dT]; ring

theorem nsq_dT {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1 / 3) : nsq (dT w) ≤ 3 := by
  obtain ⟨q2, q1, -⟩ := q_facts h0 h1
  set q := √(1 + 3 * w ^ 2)
  have : nsq (dT w) = 3 * (q⁻¹ ^ 4) := by
    have e : nsq (dT w) = 3 * (1 + 3 * w ^ 2) * q⁻¹ ^ 6 := by unfold nsq dT; ring
    rw [e, ← q2]; field_simp
  rw [this]
  have : q⁻¹ ^ 4 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ q1)
  linarith

set_option maxHeartbeats 1000000 in
/-- second order of a direction -/
theorem dirw_exp {w w₀ : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1 / 3) (h0' : 0 ≤ w₀) (h1' : w₀ ≤ 1 / 3) :
    √(nsq (dirw w - dirw w₀ - (w - w₀) • dT w₀)) ≤ 3.5 * (w - w₀) ^ 2 := by
  obtain ⟨p2, p1, pu⟩ := q_facts h0 h1
  obtain ⟨q2, q1, qu⟩ := q_facts h0' h1'
  set p := √(1 + 3 * w ^ 2) with hp
  set q := √(1 + 3 * w₀ ^ 2) with hq
  have pp : 0 < p := by linarith
  have qp : 0 < q := by linarith
  set h := w - w₀ with hh
  have a : (p - q) * (p + q) = 3 * h * (w + w₀) := by rw [hh]; linear_combination p2 - q2
  set E := p⁻¹ - q⁻¹ + 3 * w₀ * h * q⁻¹ ^ 3 with hE
  have hD : |p⁻¹ - q⁻¹| ≤ |h| := by
    have e : p⁻¹ - q⁻¹ = -(p - q) / (p * q) := by field_simp; ring
    have e2 : |p - q| ≤ |h| := by
      have : |p - q| * (p + q) = |h| * (3 * (w + w₀)) := by
        rw [← abs_of_pos (by linarith : 0 < p + q), ← abs_mul, a, abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ w + w₀), abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        ring
      nlinarith [abs_nonneg (p - q), abs_nonneg h]
    rw [e, abs_div, abs_neg, abs_of_pos (by positivity : 0 < p * q), div_le_iff₀ (by positivity)]
    have : 1 ≤ p * q := by nlinarith
    nlinarith [abs_nonneg h]
  have hEb : |E| ≤ 1.6 * h ^ 2 := by
    set M := p * q ^ 3 * (p + q) ^ 2 with hM
    have M0 : 0 < M := by positivity
    have e : E * M = -(3 * h ^ 2 * q ^ 2 * (p + q)) + 9 * w₀ * h ^ 2 * (w + w₀) * (p + 2 * q) := by
      have : E * M = (q ^ 2 * (q - p) + 3 * w₀ * h * p) * (p + q) ^ 2 := by rw [hE, hM]; field_simp
      rw [this]
      linear_combination (-q ^ 2 * (p + q) + 3 * w₀ * h * (p + 2 * q)) * a + (3 * h * q ^ 2 * (p + q)) * hh
    have b1 : 3 * q ^ 2 * (p + q) ≤ 1.6 * M := by
      have : 3 ≤ 1.6 * (p * q * (p + q)) := by nlinarith [mul_pos pp qp, mul_le_mul p1 q1 (by norm_num) pp.le]
      calc _ = q ^ 2 * (p + q) * 3 := by ring
        _ ≤ q ^ 2 * (p + q) * (1.6 * (p * q * (p + q))) := by gcongr
        _ = _ := by rw [hM]; ring
    have b2 : 9 * w₀ * (w + w₀) * (p + 2 * q) ≤ 1.6 * M := by
      have c1 : 9 * w₀ * (w + w₀) ≤ 2 := by nlinarith
      have c2 : 2 * (p + 2 * q) ≤ 1.6 * (p + q) ^ 2 := by nlinarith
      have c3 : 1 ≤ p * q ^ 3 := by
        exact one_le_mul_of_one_le_of_one_le p1 (one_le_pow₀ q1)
      calc _ ≤ 2 * (p + 2 * q) := by gcongr
        _ ≤ 1.6 * (p + q) ^ 2 := c2
        _ ≤ 1.6 * (p + q) ^ 2 * (p * q ^ 3) := le_mul_of_one_le_right (by positivity) c3
        _ = _ := by rw [hM]; ring
    have h2 := sq_nonneg h
    have d1 := mul_le_mul_of_nonneg_left b1 h2
    have d2 := mul_le_mul_of_nonneg_left b2 h2
    have d3 : 0 ≤ h ^ 2 * (3 * q ^ 2 * (p + q)) := by positivity
    have d4 : 0 ≤ h ^ 2 * (9 * w₀ * (w + w₀) * (p + 2 * q)) := by positivity
    have : |E| * M ≤ 1.6 * h ^ 2 * M := by
      rw [← abs_of_pos M0, ← abs_mul, abs_of_pos M0, e, abs_le]
      constructor <;> linarith
    exact le_of_mul_le_mul_right this M0
  have f1 : (dirw w - dirw w₀ - h • dT w₀).1 = E := by simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul, dirw, dT, ← hp, ← hq, hE]; ring
  have f2 : (dirw w - dirw w₀ - h • dT w₀).2 = h * (p⁻¹ - q⁻¹) + w₀ * E := by
    have j : q⁻¹ = q⁻¹ ^ 3 * (1 + 3 * w₀ ^ 2) := by rw [← q2]; field_simp
    simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul, dirw, dT, ← hp, ← hq, hE]
    linear_combination (h * j) - p⁻¹ * hh
  have g2 : |h * (p⁻¹ - q⁻¹) + w₀ * E| ≤ 1.5334 * h ^ 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg h0']
    have t1 : |h| * |p⁻¹ - q⁻¹| ≤ |h| * |h| := by gcongr
    rw [abs_mul_abs_self] at t1
    have t2 : w₀ * |E| ≤ 1 / 3 * (1.6 * h ^ 2) := by gcongr
    linarith [sq_nonneg h]
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  unfold nsq
  rw [f1, f2]
  have s1 := sq_le_sq' (abs_le.1 hEb).1 (abs_le.1 hEb).2
  have s2 := sq_le_sq' (abs_le.1 g2).1 (abs_le.1 g2).2
  nlinarith [sq_nonneg (h ^ 2)]

/-- distance of a lattice point from a direction -/
theorem dirw_far {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1 / 3) (b : ℤ × ℤ) : 1 ≤ nsq (lp b - dirw w) := by
  have hH := hex_of (lam := 1) (w := w) (by norm_num) le_rfl h0 (by linarith)
  rw [one_mul] at hH
  have h : 1 ≤ nsq ((1, w) : PQ) := by unfold nsq; dsimp only; nlinarith
  have := Disks.center_far_dir hH h b
  rw [nsq_sub_comm]
  convert this using 3
  unfold Disks.dir dirw
  have : nsq ((1, w) : PQ) = 1 + 3 * w ^ 2 := by unfold nsq; ring
  rw [this]
  ext
  · simp
  · simp; ring

/-- the first factor of the gradient along the tangent -/
theorem Parts.diff {rc R X eX iR ir : ℕ} {Rh x₀ : ℝ} (h : Parts rc R X eX iR ir Rh x₀) (hb : x₀ ≤ 1 + 2 ^ 53 / (rc * Rh)) :
    |2 ^ 50 * x₀ / Rh - 2 ^ 50 / rc| ≤ ((dist (X * iR / 1073741824) ir + 64 + eX * (ir + iR) / 536870912 : ℕ) : ℝ) ∧ 2 ^ 50 * x₀ / Rh ≤ eX * 525000 := by
  have hrc : (8 : ℝ) ≤ rc := by exact_mod_cast h.rc0
  have hrc1 : (rc : ℝ) ≤ 2 ^ 31 := by exact_mod_cast h.rc1
  have hRh := h.Rh0
  have f1 := fl_le (X * iR) 1073741824
  have f2 := fl_ge (X * iR) 1073741824 (by norm_num)
  have f3 := fl_ge (eX * (ir + iR)) 536870912 (by norm_num)
  push_cast [dist_cast] at f1 f2 f3 ⊢
  set A : ℝ := ((X * iR / 1073741824 : ℕ) : ℝ) with hA
  have hx := abs_le.1 h.ex
  have hi := abs_le.1 h.hiR
  have he : (3 : ℝ) ≤ eX := by exact_mod_cast h.ex3
  obtain ⟨j1, j2⟩ := h.hir
  have x0 := h.x0
  have Rp : 0 < Rh := by linarith
  set y : ℝ := 2 ^ 50 / rc with hy
  set z : ℝ := 2 ^ 50 / Rh with hz
  have z0 : 0 < z := by positivity
  have zR : z * Rh = 2 ^ 50 := by rw [hz]; field_simp
  have y0 : 2 ^ 19 ≤ y := by rw [hy, le_div_iff₀ (by linarith)]; linarith
  have iR0 : (0 : ℝ) ≤ iR := by positivity
  rw [show 2 ^ 50 * x₀ / Rh = x₀ * z by rw [hz]; ring]
  have k0 := h.exX
  have rlo := h.Rlo
  have k1 : x₀ * 2 ^ 31 ≤ eX * (1.001 * Rh) := by
    have := mul_le_mul_of_nonneg_left (by linarith : (R : ℝ) + 2 ≤ 1.001 * Rh) (by linarith : (0 : ℝ) ≤ eX)
    linarith
  constructor
  · have b1 : (X : ℝ) * iR / 1073741824 ≤ x₀ * z + (eX * iR / 1073741824 + 3 * x₀) := by
      rw [div_le_iff₀ (by norm_num)]
      have : (X : ℝ) * iR ≤ (2 ^ 30 * x₀ + eX) * iR := by gcongr; linarith
      have t : x₀ * iR ≤ x₀ * (z + 3) := mul_le_mul_of_nonneg_left (by linarith) x0
      have : (eX * iR / 1073741824 : ℝ) * 1073741824 = eX * iR := by ring
      nlinarith
    have b2 : x₀ * z - (eX * iR / 1073741824 + 3 * x₀) ≤ (X : ℝ) * iR / 1073741824 := by
      rw [le_div_iff₀ (by norm_num)]
      have : (2 ^ 30 * x₀ - eX) * iR ≤ (X : ℝ) * iR := by gcongr; linarith
      have t : x₀ * (z - 3) ≤ x₀ * iR := mul_le_mul_of_nonneg_left (by linarith) x0
      have : (eX * iR / 1073741824 : ℝ) * 1073741824 = eX * iR := by ring
      nlinarith
    have b3 : 3 * x₀ ≤ 60 + eX * ir / 536870912 := by
      by_cases hc : 2 ^ 49 ≤ (rc : ℝ) * Rh
      · have : (2 : ℝ) ^ 53 / (rc * Rh) ≤ 16 := by rw [div_le_iff₀ (by positivity)]; linarith
        have : (0 : ℝ) ≤ eX * ir / 536870912 := by positivity
        linarith
      · push Not at hc
        have e2 : Rh ≤ y / 2 := by rw [hy, div_div, le_div_iff₀ (by positivity)]; linarith
        have e3 : (eX : ℝ) * (1.001 * Rh) ≤ eX * (1.002 / 2 * ir) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have e4 : (eX : ℝ) * (1.002 / 2 * ir) = eX * ir / 536870912 * (536870912 * 0.501) := by ring
        have e5 : (0 : ℝ) ≤ eX * ir / 536870912 := by positivity
        rw [e4] at e3; linarith
    have b4 : (eX : ℝ) * iR / 1073741824 ≤ eX * iR / 536870912 := by gcongr; norm_num
    have b5 : (eX : ℝ) * (ir + iR) / 536870912 = eX * ir / 536870912 + eX * iR / 536870912 := by ring
    have b6 : |x₀ * z - A| ≤ 1 + (eX * iR / 1073741824 + 3 * x₀) := by rw [abs_le]; constructor <;> linarith
    have b7 : |(ir : ℝ) - y| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    rw [show x₀ * z - y = (x₀ * z - A) + (A - ir) + (ir - y) by ring]
    have := abs_add_three (x₀ * z - A) (A - ir) (ir - y)
    linarith
  · have := mul_le_mul_of_nonneg_right k1 z0.le
    have e : (eX : ℝ) * (1.001 * Rh) * z = eX * 1.001 * 2 ^ 50 := by rw [← zR]; ring
    rw [e] at this
    linarith

set_option maxHeartbeats 4000000 in
/-- **the model of `M` on a box of directions** -/
theorem modelM_ok {n : MNode} {rc a L1 L2 : ℕ} {b : ℤ × ℤ} (hn : MNodeOK n) (hc : CellOK rc a) (h1 : L1 ≤ 512) (h2 : L2 ≤ 512) (hl : lOf L1 L2 = lp b)
    (hf : far (mkCel rc a) (nsqL L1 L2) = false) :
    MdlOK (modelM (mkCel rc a) n L1 L2 (distM n L1 L2 (nsqL L1 L2)) (Nat.sqrt (distM n L1 L2 (nsqL L1 L2)))) n.box n.cen
      (fun ε p => xf (rOf rc a ε) (lOf L1 L2) (dirw p.1)) := by
  have hrho := hn.rho_le
  have p : ((p50 : ℕ) : ℝ) = 2 ^ 50 := by norm_num [p50_eq]
  have wv1 : 3 * (n.wv : ℝ) ≤ 2 ^ 25 := by exact_mod_cast hn.wv_le
  have wv0 : (0 : ℝ) ≤ n.wv := by positivity
  set l := lOf L1 L2 with hld
  set w₀ : ℝ := n.wv / 2 ^ 25 with hw0
  have w1 : w₀ ≤ 1 / 3 := by rw [hw0]; linarith
  have w0 : 0 ≤ w₀ := by positivity
  set c : PQ := ((n.U1 : ℝ) / 2 ^ 50, (n.U2 : ℝ) / 2 ^ 50) with hcd
  set δ : PQ := c - dirw w₀ with hδ
  have d1 : |δ.1| ≤ 2 / 2 ^ 50 := hn.U1
  have d2 : |δ.2| ≤ 2 / 2 ^ 50 := hn.U2
  have dn : √(nsq δ) ≤ 1 / 2 ^ 48 := by
    rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
    have := sq_le_sq' (abs_le.1 d1).1 (abs_le.1 d1).2
    have := sq_le_sq' (abs_le.1 d2).1 (abs_le.1 d2).2
    unfold nsq; linarith
  have dn0 := Real.sqrt_nonneg (nsq δ)
  have u1 : √(nsq (dirw w₀)) = 1 := by rw [nsq_dirw, Real.sqrt_one]
  have hcδ : c = dirw w₀ + δ := by rw [hδ]; abel
  have ce : |nsq c - 1| ≤ 9 / 2 ^ 50 := by
    have e : nsq c - 1 = 2 * ip (dirw w₀) δ + nsq δ := by rw [hcδ, ← nsq_dirw w₀]; simp only [nsq, ip, Prod.fst_add, Prod.snd_add]; ring
    have a1 := ip_abs_le (dirw w₀) δ
    rw [u1, one_mul] at a1
    have a2 : nsq δ ≤ (1 / 2 ^ 48) ^ 2 := by rw [← Real.sq_sqrt (PartA1.nsq_nonneg δ)]; exact pow_le_pow_left₀ dn0 dn 2
    have a3 := PartA1.nsq_nonneg δ
    have a4 := abs_le.1 a1
    rw [e, abs_le]; constructor <;> linarith
  have ce' := abs_le.1 ce
  have hc2 : nsq c ≤ 1.3334 := by linarith
  have hfar := dirw_far w0 w1 b
  rw [← hl] at hfar
  have hD : 28800000 ≤ 2 ^ 25 * √(nsq (l - c)) := by
    have t := sqrt_nsq_add_le (l - c) δ
    rw [show l - c + δ = l - dirw w₀ by rw [hδ]; abel] at t
    have : 1 ≤ √(nsq (l - dirw w₀)) := Real.one_le_sqrt.2 hfar
    linarith
  -- `rc² + 2^50 (|l|² - 2 c·l) ≥ 0`
  have rcp : (8 : ℝ) ≤ rc := by exact_mod_cast hc.rc0
  have hHb : 0 ≤ rc ^ 2 + 2 ^ 50 * (nsq l - 2 * ip c l) := by
    have a0 : 0 ≤ nsq l - 2 * ip (dirw w₀) l := by
      have := nsq_sub' l (dirw w₀)
      rw [nsq_dirw, show ip l (dirw w₀) = ip (dirw w₀) l by simp only [ip]; ring] at this
      linarith
    have a1 := ip_abs_le (dirw w₀) l
    have a2 := ip_abs_le δ l
    rw [u1, one_mul] at a1
    have e : ip c l = ip (dirw w₀) l + ip δ l := by rw [hcδ]; simp only [ip, Prod.fst_add, Prod.snd_add]; ring
    set s := √(nsq l) with hs
    have s0 : 0 ≤ s := Real.sqrt_nonneg _
    have s2 : s ^ 2 = nsq l := Real.sq_sqrt (PartA1.nsq_nonneg _)
    have a3 : √(nsq δ) * s ≤ 1 / 2 ^ 48 * s := by gcongr
    have a4 := abs_le.1 a1
    have a5 := abs_le.1 (a2.trans a3)
    rw [e]
    by_cases hs8 : s ≤ 8
    · nlinarith
    · push Not at hs8
      have : 6 * s ≤ nsq l - 2 * ip (dirw w₀) l := by nlinarith
      nlinarith
  have e0 : 2 ^ 50 * (nsq l - 2 * ip c l) = (nsqL L1 L2 : ℝ) * 2 ^ 50 + 512 * n.U1 + 1536 * n.U2 - (2 * L1 * n.U1 + 6 * L2 * n.U2) := by
    rw [nsqL_cast, ← hld]
    simp only [ip, hcd, show l.1 = (L1 : ℝ) - 256 from rfl, show l.2 = (L2 : ℝ) - 256 from rfl]; ring
  have hRne : 0 ≤ 2 ^ 50 * nsq (l - c) + (2 ^ 50 - 2 ^ 50 * nsq c) := by
    have : nsq (l - c) = √(nsq (l - c)) ^ 2 := (Real.sq_sqrt (PartA1.nsq_nonneg _)).symm
    have t : 0.85 ≤ √(nsq (l - c)) := by linarith
    rw [this]; nlinarith
  have e2 : 2 ^ 50 * (nsq l - 2 * ip c l) + 2 ^ 50 = 2 ^ 50 * nsq (l - c) + (2 ^ 50 - 2 ^ 50 * nsq c) := by
    rw [nsq_sub', show ip l c = ip c l by simp only [ip]; ring]; ring
  have e1 : 2 * L1 * n.U1 + 6 * L2 * n.U2 ≤ (nsqL L1 L2 + 1) * p50 + 512 * n.U1 + 1536 * n.U2 := by
    have q : (0 : ℝ) ≤ 2 ^ 50 * (nsq l - 2 * ip c l) + 2 ^ 50 := by rw [e2]; exact hRne
    rw [e0] at q
    have : ((2 * L1 * n.U1 + 6 * L2 * n.U2 : ℕ) : ℝ) ≤ (((nsqL L1 L2 + 1) * p50 + 512 * n.U1 + 1536 * n.U2 : ℕ) : ℝ) := by push_cast [p]; linarith
    exact_mod_cast this
  set N := distM n L1 L2 (nsqL L1 L2) with hN
  have hNr : (N : ℝ) = 2 ^ 50 * (nsq l - 2 * ip c l) + 2 ^ 50 := by
    rw [hN]; unfold distM; rw [Nat.cast_sub e1, e0]; push_cast [p]; ring
  have hNp : p50 ≤ rc * rc + N := by
    have : ((p50 : ℕ) : ℝ) ≤ ((rc * rc + N : ℕ) : ℝ) := by push_cast [p]; rw [hNr]; linarith
    exact_mod_cast this
  have hPr : ((rc * rc + N - p50 : ℕ) : ℝ) = rc ^ 2 + 2 ^ 50 * (nsq l - 2 * ip c l) := by
    rw [Nat.cast_sub hNp]; push_cast [p]; rw [hNr]; ring
  have hNd : |(N : ℝ) - 2 ^ 50 * nsq (l - c)| ≤ 16 := by
    rw [hNr, e2, abs_le]; constructor <;> linarith
  set R := Nat.sqrt N with hR
  set X := (rc * rc + N - p50) * 1073741824 / (2 * rc * R) with hX
  set eX := 4 + 2 * X / R + 2048 / rc with heX
  obtain ⟨P, hb, hRr, hlR⟩ := parts_of (eX := eX) hc hf hc2 hD hPr hNd hR (by rw [← hX, heX, add_right_comm, add_assoc]; exact Nat.add_le_add (by norm_num) (Nat.le_add_left _ _))
  rw [← hld, ← hX] at P
  rw [← hld] at hb hRr hlR
  set x₀ := xf (rc / 2 ^ 25) l c with hx0
  set Rh := 2 ^ 25 * √(nsq (l - c)) with hRh
  have Rp : 0 < Rh := by linarith
  have x0p := P.x0
  have D0 : 0 < √(nsq (l - c)) := by linarith
  obtain ⟨df, hAs⟩ := P.diff hb
  set iR := p50 / R with hiR
  set ir := p50 / rc with hir
  set A := X * iR / 1073741824 with hA
  set t2 := X * ir / 1073741824 with ht2
  set exr := 8 + 3 * (eX * ir / 1073741824 + 1) with hexr
  set lt := 3 * dist (L2 * 33554432 + 256 * n.wv) (L1 * n.wv + c256) with hlt
  set g1 := (dist A ir + 64 + (eX * (ir + iR) / 536870912)) * (lt + 1) / 33554432 + 2 + eX / 134217728 with hg1
  set gb := ((X + eX) / 32 + 1 + (R + 40000000) * (ir + 1) / 33554432 + 1) * (iR + 5) / 33554432 + 1 with hgb
  set ez := gb * (n.ze + 1) / 1073741824 + 1 with hez
  set VG := (n.el * g1 / 32768 + 1) * (iR + 5) / 1073741824 + 1 with hVG
  set V := dist iR t2 * a / 1048576 + 1 + (exr * a / 1048576 + 1) + VG + ez with hV
  have c256r : ((c256 : ℕ) : ℝ) = 256 * 2 ^ 25 := by rw [c256_eq]; norm_num
  have B (η : PQ) : 2 ^ 25 * |gvec l c (rc / 2 ^ 25) x₀ η| ≤ gb * √(nsq η) := by
    have a1 := gvec_abs (c := c) D0 (by positivity : (0 : ℝ) < rc / 2 ^ 25) x0p η
    have a2 := gb_ok P (Ln := 2 ^ 25 * √(nsq l)) (by positivity) (by linarith [P.Rhi])
    rw [← hgb, show Rh / 2 ^ 25 = √(nsq (l - c)) by rw [hRh]; ring, show 2 ^ 25 * √(nsq l) / rc = √(nsq l) / (rc / 2 ^ 25) by field_simp] at a2
    calc _ ≤ 2 ^ 25 * ((x₀ + √(nsq l) / (rc / 2 ^ 25)) / √(nsq (l - c)) * √(nsq η)) := by gcongr
      _ ≤ _ := by rw [← mul_assoc]; gcongr
  have T3 := nsq_dT w0 w1
  have Ts : √(nsq (dT w₀)) ≤ √3 := Real.sqrt_le_sqrt T3
  have s3 : √3 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  -- gradient along the tangent
  have G : |gvec l c (rc / 2 ^ 25) x₀ (dT w₀)| * Rh ≤ (g1 : ℝ) := by
    obtain ⟨q2, q1, qu⟩ := q_facts w0 w1
    have z1 : |ip c (dT w₀)| ≤ 1 / 2 ^ 47 := by
      rw [hcδ, show ip (dirw w₀ + δ) (dT w₀) = ip (dirw w₀) (dT w₀) + ip δ (dT w₀) by simp only [ip, Prod.fst_add, Prod.snd_add]; ring, ip_dirw_dT, zero_add]
      refine (ip_abs_le _ _).trans ?_
      have := mul_le_mul dn (Ts.trans s3) (Real.sqrt_nonneg _) (by norm_num)
      linarith
    have z2 : 2 ^ 25 * |ip l (dT w₀)| ≤ (lt : ℝ) := by
      have e : ip l (dT w₀) = 3 * (l.2 - w₀ * l.1) * (√(1 + 3 * w₀ ^ 2))⁻¹ ^ 3 := by simp only [ip, dT]; ring
      have e' : (lt : ℝ) = 2 ^ 25 * (3 * |l.2 - w₀ * l.1|) := by
        rw [hlt]; push_cast [dist_cast, c256r]
        rw [show 2 ^ 25 * (3 * |l.2 - w₀ * l.1|) = 3 * |2 ^ 25 * (l.2 - w₀ * l.1)| by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 25)]; ring]
        congr 2
        rw [hw0, show l.1 = (L1 : ℝ) - 256 from rfl, show l.2 = (L2 : ℝ) - 256 from rfl]; ring
      rw [e, e', abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_nonneg (by positivity : (0 : ℝ) ≤ (√(1 + 3 * w₀ ^ 2))⁻¹ ^ 3)]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ q1))
    have e1 : gvec l c (rc / 2 ^ 25) x₀ (dT w₀) * Rh = (2 ^ 50 * x₀ / Rh - 2 ^ 50 / rc) * ip l (dT w₀) - 2 ^ 50 * x₀ / Rh * ip c (dT w₀) := by
      rw [gvec, hRh, show ip (l - c) (dT w₀) = ip l (dT w₀) - ip c (dT w₀) by simp only [ip, Prod.fst_sub, Prod.snd_sub]; ring]; field_simp; ring
    rw [show |gvec l c (rc / 2 ^ 25) x₀ (dT w₀)| * Rh = |gvec l c (rc / 2 ^ 25) x₀ (dT w₀) * Rh| by rw [abs_mul, abs_of_pos Rp], e1]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg (mul_nonneg (by norm_num) x0p) Rp.le : 0 ≤ 2 ^ 50 * x₀ / Rh)]
    set DD := dist A ir + 64 + (eX * (ir + iR) / 536870912) with hDD
    have f1 := fl_ge (DD * (lt + 1)) 33554432 (by norm_num)
    have f2 := fl_ge eX 134217728 (by norm_num)
    have y1 : |2 ^ 50 * x₀ / Rh - 2 ^ 50 / rc| * |ip l (dT w₀)| ≤ (DD : ℝ) * (lt / 2 ^ 25) :=
      mul_le_mul df (by rw [le_div_iff₀ (by norm_num)]; linarith) (abs_nonneg _) (by positivity)
    have y2 : 2 ^ 50 * x₀ / Rh * |ip c (dT w₀)| ≤ eX * 525000 * (1 / 2 ^ 47) := mul_le_mul hAs z1 (abs_nonneg _) (by positivity)
    have DD0 : (0 : ℝ) ≤ DD := by positivity
    have eX0 : (0 : ℝ) ≤ eX := by positivity
    rw [hg1]; push_cast at f1 f2 ⊢
    have y3 : (DD : ℝ) * (lt / 2 ^ 25) ≤ DD * (lt + 1) / 33554432 := by
      rw [← mul_div_assoc]; norm_num; gcongr; linarith
    norm_num at y1 y2 y3 ⊢
    linarith
  refine ⟨((iR : ℝ) - t2) * a / 1048576, gvec l c (rc / 2 ^ 25) x₀ (dT w₀), 0, slope_sign iR t2 a, ?_, ?_⟩
  · have := B (dT w₀)
    have t : (gb : ℝ) * √(nsq (dT w₀)) ≤ gb * 2 := by gcongr; exact Ts.trans s3
    show _ ≤ ((2 * gb : ℕ) : ℝ) / 2 ^ 25
    rw [le_div_iff₀ (by norm_num), abs_zero, add_zero]; push_cast; linarith
  · intro ε hε q hq
    obtain ⟨-, y1, y2, y3⟩ := hq
    have n1 : n.cen.1 = w₀ := rfl
    rw [n1]
    change |q.1 - w₀| ≤ _ at y1
    set h := q.1 - w₀ with hh
    set ρ' : PQ := dirw q.1 - dirw w₀ - h • dT w₀ - δ with hρ'
    set η : PQ := dirw q.1 - c with hη
    have eη : η = h • dT w₀ + (1 : ℝ) • ρ' := by rw [hη, hρ', hcδ, one_smul]; abel
    have hz1 : (1 : ℝ) ≤ n.ze := by exact_mod_cast hn.ze_pos
    have hze := hn.ze
    have h2' : h ^ 2 ≤ (n.el / 2 ^ 25 : ℝ) ^ 2 := sq_le_sq' (abs_le.1 y1).1 (abs_le.1 y1).2
    have r1 : √(nsq ρ') ≤ ((n.ze : ℝ) + 1) / 2 ^ 35 := by
      have a1 := dirw_exp y2 y3 w0 w1
      have a2 := sqrt_nsq_add_le (dirw q.1 - dirw w₀ - h • dT w₀) (-δ)
      rw [← sub_eq_add_neg, ← hρ', show nsq (-δ) = nsq δ by simp [nsq]] at a2
      linarith
    have r2 : √(nsq η) ≤ (n.rho : ℝ) / 2 ^ 25 := by
      have a3 := sqrt_nsq_add_le (h • dT w₀) ρ'
      rw [one_smul] at eη
      rw [← eη] at a3
      have a4 : √(nsq (h • dT w₀)) ≤ √3 * (n.el / 2 ^ 25) := by
        have : nsq (h • dT w₀) = h ^ 2 * nsq (dT w₀) := by simp only [nsq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
        rw [this, Real.sqrt_mul (sq_nonneg h), Real.sqrt_sq_eq_abs, mul_comm]
        exact mul_le_mul Ts y1 (abs_nonneg _) (Real.sqrt_nonneg _)
      have a5 := hn.rho
      linarith
    have eG : gvec l c (rc / 2 ^ 25) x₀ η = h * gvec l c (rc / 2 ^ 25) x₀ (dT w₀) + 1 * gvec l c (rc / 2 ^ 25) x₀ ρ' := by rw [eη, gvec_add]
    have hv : |2 ^ 30 * (gvec l c (rc / 2 ^ 25) x₀ (dT w₀) * h)| ≤ (VG : ℝ) := by
      refine le_trans ?_ (VG_ok (S := n.el * g1) P)
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 30), le_div_iff₀ Rp]
      have a2 := mul_le_mul y1 G (by positivity) (by positivity)
      push_cast
      nlinarith
    have hr : |2 ^ 30 * gvec l c (rc / 2 ^ 25) x₀ η - 2 ^ 30 * (gvec l c (rc / 2 ^ 25) x₀ (dT w₀) * h)| ≤ (ez : ℝ) := by
      rw [eG, show 2 ^ 30 * (h * gvec l c (rc / 2 ^ 25) x₀ (dT w₀) + 1 * gvec l c (rc / 2 ^ 25) x₀ ρ') - 2 ^ 30 * (gvec l c (rc / 2 ^ 25) x₀ (dT w₀) * h) = 2 ^ 30 * gvec l c (rc / 2 ^ 25) x₀ ρ' by ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 30)]
      have a1 := B ρ'
      have a2 : (gb : ℝ) * √(nsq ρ') ≤ gb * ((n.ze + 1) / 2 ^ 35) := by gcongr
      have a3 := fl_ge (gb * (n.ze + 1)) 1073741824 (by norm_num)
      rw [hez]; push_cast at a3 ⊢
      refine le_trans ?_ a3
      rw [le_div_iff₀ (by norm_num)]
      linarith
    have F := assemble (eX := eX) (rho := n.rho) (η := η) (VG := VG) (ez := ez) (V := V) hc P hRh hx0 hb hrho r2 hε rfl hv hr hexr ht2 (by rw [hV])
    rw [show c + η = dirw q.1 by rw [hη]; abel] at F
    show |_ + 2 ^ 30 * (gvec l c (rc / 2 ^ 25) x₀ (dT w₀) * h + 0 * (q.2 - n.cen.2))| ≤ (V : ℝ) ∧ _
    rw [zero_mul, add_zero]
    exact F
end
end SigmaFifteen.One
