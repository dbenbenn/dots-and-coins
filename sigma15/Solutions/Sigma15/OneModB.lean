import Solutions.Sigma15.OneModA
import Solutions.Sigma15.OneSpec
/-!
# From the rounded parts to the affine model: what `model` and `modelM` share
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
namespace SigmaFifteen.One
open SigmaFourteen OneArc
noncomputable section

theorem abs30 (x : ℝ) : 2 ^ 30 * |x| = |2 ^ 30 * x| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 30)]

/-- conditions on a cell -/
structure CellOK (rc a : ℕ) : Prop where
  a0 : 0 < a
  a1 : a ≤ 2 ^ 24
  h8 : 8 * a ≤ rc
  rc1 : rc ≤ 2 ^ 31
theorem CellOK.rc0 {rc a : ℕ} (h : CellOK rc a) : 8 ≤ rc := by have := h.a0; have := h.h8; omega

/-- upper bound of the gradient -/
theorem gb_ok {rc R X eX iR ir : ℕ} {Rh x₀ Ln : ℝ} (h : Parts rc R X eX iR ir Rh x₀) (h0 : 0 ≤ Ln) (h1 : Ln ≤ R + 40000000) :
    2 ^ 25 * ((x₀ + Ln / rc) / (Rh / 2 ^ 25)) ≤ ((((X + eX) / 32 + 1 + (R + 40000000) * (ir + 1) / 33554432 + 1) * (iR + 5) / 33554432 + 1 : ℕ) : ℝ) := by
  have hrc : (8 : ℝ) ≤ rc := by exact_mod_cast h.rc0
  have hRh := h.Rh0
  have x0 := h.x0
  have f1 := fl_ge (X + eX) 32 (by norm_num)
  have f2 := fl_ge ((R + 40000000) * (ir + 1)) 33554432 (by norm_num)
  have f3 := fl_ge (((X + eX) / 32 + 1 + (R + 40000000) * (ir + 1) / 33554432 + 1) * (iR + 5)) 33554432 (by norm_num)
  push_cast at f1 f2 f3 ⊢
  refine le_trans ?_ f3
  have hx := abs_le.1 h.ex
  have hi := abs_le.1 h.hiR
  have a1 : 2 ^ 25 * x₀ ≤ (((X + eX) / 32 : ℕ) : ℝ) + 1 := by push_cast; linarith
  have a2 : 2 ^ 25 * (Ln / rc) ≤ (((R + 40000000) * (ir + 1) / 33554432 : ℕ) : ℝ) + 1 := by
    push_cast
    refine le_trans ?_ f2
    rw [le_div_iff₀ (by norm_num)]
    calc _ = Ln * (2 ^ 50 / rc) := by ring
      _ ≤ _ := mul_le_mul h1 (by linarith [h.hir.1]) (by positivity) (by positivity)
  push_cast at a1 a2
  rw [le_div_iff₀ (by norm_num)]
  calc _ = (2 ^ 25 * x₀ + 2 ^ 25 * (Ln / rc)) * (2 ^ 50 / Rh) := by field_simp; ring
    _ ≤ _ := mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)

/-- `L`, the linear part, in units of `x` -/
def gvec (l c : PQ) (rc x₀ : ℝ) (η : PQ) : ℝ := (x₀ * ip (l - c) η / √(nsq (l - c)) - ip l η / rc) / √(nsq (l - c))

theorem gvec_abs {l c : PQ} {rc x₀ : ℝ} (h0 : 0 < √(nsq (l - c))) (hrc : 0 < rc) (hx : 0 ≤ x₀) (η : PQ) :
    |gvec l c rc x₀ η| ≤ (x₀ + √(nsq l) / rc) / √(nsq (l - c)) * √(nsq η) := by
  unfold gvec
  rw [abs_div, abs_of_pos h0, div_mul_eq_mul_div]
  gcongr
  refine (abs_sub _ _).trans ?_
  rw [abs_div, abs_div, abs_mul, abs_of_pos h0, abs_of_pos hrc, abs_of_nonneg hx, add_mul]
  have a := ip_abs_le (l - c) η
  have b := ip_abs_le l η
  refine add_le_add ?_ ?_
  · rw [div_le_iff₀ h0]; calc _ ≤ x₀ * (√(nsq (l - c)) * √(nsq η)) := by gcongr
      _ = _ := by ring
  · rw [div_mul_eq_mul_div]; gcongr

set_option maxHeartbeats 1000000 in
theorem assemble {rc a R X eX iR rho : ℕ} {l c η : PQ} {x₀ Rh ε g gm : ℝ} (hc : CellOK rc a) (h : Parts rc R X eX iR (p50 / rc) Rh x₀)
    (hRh : Rh = 2 ^ 25 * √(nsq (l - c))) (hx : x₀ = xf (rc / 2 ^ 25) l c) (hb : x₀ ≤ 1 + 2 ^ 53 / (rc * Rh)) (hrho : rho ≤ 2 ^ 22)
    (hη : √(nsq η) ≤ rho / 2 ^ 25) (hε : ε ∈ Set.Icc (-1 : ℝ) 1) (hg : g = 2 ^ 30 * gvec l c (rc / 2 ^ 25) x₀ η)
    {VG ez V : ℕ} (h1 : |gm| ≤ VG) (h2 : |g - gm| ≤ ez) {exr t2 : ℕ} (hexr : exr = 8 + 3 * (eX * (p50 / rc) / 1073741824 + 1)) (ht2 : t2 = X * (p50 / rc) / 1073741824)
    (hV : dist iR t2 * a / 1048576 + 1 + (exr * a / 1048576 + 1) + VG + ez ≤ V) :
    |((iR : ℝ) - t2) * a / 1048576 * ε + gm| ≤ (V : ℝ) ∧
    |2 ^ 30 * xf (rOf rc a ε) l (c + η) - (X + (((iR : ℝ) - t2) * a / 1048576 * ε + gm))| ≤
      ((remQ (mkCel rc a) (X + eX) V (p50 / (R - rho) + 2) rho + eX + (exr * a / 1048576 + 2) + ez : ℕ) : ℝ) := by
  have hrc : (8 : ℝ) ≤ rc := by exact_mod_cast h.rc0
  have a0 : (0 : ℝ) < a := by exact_mod_cast hc.a0
  have h8 : 8 * (a : ℝ) ≤ rc := by exact_mod_cast hc.h8
  have hRh0 := h.Rh0
  have x0 := h.x0
  have hrho' : (rho : ℝ) ≤ 2 ^ 22 := by exact_mod_cast hrho
  set D := √(nsq (l - c)) with hD
  have D0 : 0 < D := by linarith
  have eab : |ε| ≤ 1 := abs_le.2 hε
  have hsl := h.slope hb
  rw [← hexr, ← ht2] at hsl
  set t' : ℝ := ((iR : ℝ) - t2) * a / 1048576 with ht'
  set t : ℝ := (2 ^ 50 / Rh - 2 ^ 50 * x₀ / rc) * a / 1048576 with ht
  have f1 := fl_ge (exr * a) 1048576 (by norm_num)
  have f2 := fl_ge (dist iR t2 * a) 1048576 (by norm_num)
  push_cast [dist_cast] at f1 f2
  have dt : |t' - t| ≤ ((exr * a / 1048576 : ℕ) : ℝ) + 1 := by
    push_cast
    refine le_trans ?_ f1
    rw [ht', ht, ← sub_div, ← sub_mul, abs_div, abs_mul, abs_of_pos a0, abs_of_pos (by norm_num : (0 : ℝ) < 1048576)]
    gcongr
  have ta : |t'| ≤ ((dist iR t2 * a / 1048576 : ℕ) : ℝ) + 1 := by
    push_cast
    refine le_trans (le_of_eq ?_) f2
    rw [ht', abs_div, abs_mul, abs_of_pos a0, abs_of_pos (by norm_num : (0 : ℝ) < 1048576)]
  have hV' : ((dist iR t2 * a / 1048576 : ℕ) : ℝ) + 1 + (((exr * a / 1048576 : ℕ) : ℝ) + 1) + VG + ez ≤ V := by exact_mod_cast hV
  have ez0 : (0 : ℝ) ≤ ez := by positivity
  have m1 : |t' * ε| ≤ |t'| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) eab
  have m2 : |(t' - t) * ε| ≤ |t' - t| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) eab
  have w0 : (0 : ℝ) ≤ ((exr * a / 1048576 : ℕ) : ℝ) := by positivity
  refine ⟨(abs_add_le _ _).trans (by linarith), ?_⟩
  -- the true linear part
  have hL : 2 ^ 30 * ((1 / D - x₀ / (rc / 2 ^ 25)) * (a / 2 ^ 25 * ε) + gvec l c (rc / 2 ^ 25) x₀ η) = t * ε + g := by
    rw [hg, ht, hRh]; field_simp; ring
  have hLV : |(1 / D - x₀ / (rc / 2 ^ 25)) * (a / 2 ^ 25 * ε) + gvec l c (rc / 2 ^ 25) x₀ η| ≤ (V : ℝ) / 2 ^ 30 := by
    rw [le_div_iff₀ (by norm_num), mul_comm, abs30, hL,
      show t * ε + g = t' * ε - (t' - t) * ε + (gm + (g - gm)) by ring]
    refine (abs_add_le _ _).trans ?_
    have := abs_sub (t' * ε) ((t' - t) * ε)
    have := abs_add_le gm (g - gm)
    linarith
  have hr : (a : ℝ) / 2 ^ 25 < rc / 2 ^ 25 := by gcongr; have := hc.a0; have := hc.h8; omega
  have hd : (rho : ℝ) / 2 ^ 25 < D := by rw [div_lt_iff₀ (by norm_num)]; linarith
  have hεa : |(a : ℝ) / 2 ^ 25 * ε| ≤ (a : ℝ) / 2 ^ 25 := by rw [abs_mul, abs_of_pos (by positivity)]; exact mul_le_of_le_one_right (by positivity) eab
  have M := model_real (l := l) (c := c) (η := η) (by positivity : (0 : ℝ) ≤ a / 2 ^ 25) hr hεa hη hd hx x0 hLV
  rw [show (rc : ℝ) / 2 ^ 25 + a / 2 ^ 25 * ε = rOf rc a ε by rw [rOf]; ring, ← hD] at M
  have Rr : 28799990 ≤ (R : ℝ) := by linarith [h.Rhi]
  have hRn : rho < R := by
    have : (rho : ℝ) < R := by linarith
    exact_mod_cast this
  have hv : 2 ^ 25 * (1 / (D - rho / 2 ^ 25)) ≤ ((p50 / (R - rho) + 2 : ℕ) : ℝ) := by
    have := fl_ge p50 (R - rho) (by omega)
    push_cast [Nat.cast_sub hRn.le] at this ⊢
    rw [show ((p50 : ℕ) : ℝ) = 2 ^ 50 by norm_num [p50_eq]] at this
    have e : 2 ^ 25 * (1 / (D - rho / 2 ^ 25)) = 2 ^ 50 / (Rh - rho) := by rw [hRh]; field_simp
    rw [e]
    have q : (2 : ℝ) ^ 50 / (Rh - rho) ≤ 2 ^ 50 / (R - rho) + 1 := by
      have k1 : (24000000 : ℝ) ≤ R - rho := by linarith
      have k2 : (24000000 : ℝ) ≤ Rh - rho := by linarith
      rw [div_le_iff₀ (by linarith), add_mul, one_mul]
      have : 2 ^ 50 / ((R : ℝ) - rho) * (Rh - rho) ≥ 2 ^ 50 / ((R : ℝ) - rho) * ((R - rho) - 1 / 4) :=
        mul_le_mul_of_nonneg_left (by linarith [h.Rlo]) (by have : (0 : ℝ) < R - rho := by linarith
                                                            positivity)
      have e2 : 2 ^ 50 / ((R : ℝ) - rho) * (R - rho) = 2 ^ 50 := div_mul_cancel₀ _ (by linarith)
      have e3 : 2 ^ 50 / ((R : ℝ) - rho) ≤ 47000000 := by rw [div_le_iff₀ (by linarith)]; linarith
      linarith
    linarith
  have hα : 2 ^ 30 * ((a : ℝ) / 2 ^ 25 / (rc / 2 ^ 25 - a / 2 ^ 25)) ≤ ((mkCel rc a).av : ℝ) := by
    have hh : a < rc := by have := hc.a0; have := hc.h8; omega
    have := fl_ge (1073741824 * a) (rc - a) (by omega)
    show _ ≤ ((1073741824 * a / (rc - a) + 1 : ℕ) : ℝ)
    push_cast [Nat.cast_sub hh.le] at this ⊢
    refine le_trans (le_of_eq ?_) this
    have : (rc : ℝ) - a ≠ 0 := by linarith
    field_simp; norm_num
  have hxs := abs_le.1 h.ex
  have Qk := remQ_ok (C := mkCel rc a) (X := X + eX) (V := V) (u := p50 / (R - rho) + 2) (rho := rho)
    (α := (a : ℝ) / 2 ^ 25 / (rc / 2 ^ 25 - a / 2 ^ 25)) (v := 1 / (D - rho / 2 ^ 25)) (ρ := rho / 2 ^ 25) (aR := a / 2 ^ 25) (x₀ := x₀) (V₀ := V / 2 ^ 30)
    (div_nonneg (by positivity) (by linarith)) (by have : 0 < D - rho / 2 ^ 25 := by linarith
                                                   positivity) (by positivity) x0 (by positivity) hα hv le_rfl rfl
    (by push_cast; linarith) (by rw [mul_div_cancel₀ _ (by norm_num)])
  rw [mul_one_div] at Qk
  have M' := mul_le_mul_of_nonneg_left M (by norm_num : (0 : ℝ) ≤ 2 ^ 30)
  have M2 := M'.trans Qk
  rw [abs30, mul_sub, mul_sub] at M2
  have hL' : 2 ^ 30 * ((1 / D - x₀ / (rc / 2 ^ 25)) * (a / 2 ^ 25 * ε) + (x₀ * ip (l - c) η / D - ip l η / (rc / 2 ^ 25)) / D) = t * ε + g := hL
  rw [hL'] at M2
  push_cast
  rw [show 2 ^ 30 * xf (rOf rc a ε) l (c + η) - (X + (t' * ε + gm)) =
    (2 ^ 30 * xf (rOf rc a ε) l (c + η) - 2 ^ 30 * x₀ - (t * ε + g)) - (((X : ℝ) - 2 ^ 30 * x₀) + ((t' - t) * ε - (g - gm))) by ring]
  refine (abs_sub _ _).trans ?_
  have q1 := abs_add_le ((X : ℝ) - 2 ^ 30 * x₀) ((t' - t) * ε - (g - gm))
  have q2 := abs_sub ((t' - t) * ε) (g - gm)
  have q3 := h.ex
  push_cast at dt
  have q4 : |((X : ℝ) - 2 ^ 30 * x₀) + ((t' - t) * ε - (g - gm))| ≤ eX + (((exr * a / 1048576 : ℕ) : ℝ) + 2) + ez := by
    refine (q1.trans (add_le_add q3 (q2.trans (add_le_add (m2.trans dt) h2)))).trans ?_
    push_cast; linarith
  refine (add_le_add M2 q4).trans (le_of_eq ?_)
  push_cast; ring

/-- the sign of the slope -/
theorem slope_sign (iR t2 a : ℕ) : |((iR : ℝ) - t2) * a / 1048576 + sgn (decide (iR < t2)) (dist iR t2 * a / 1048576)| ≤ 1 := by
  have f1 := fl_le (dist iR t2 * a) 1048576
  have f2 := fl_ge (dist iR t2 * a) 1048576 (by norm_num)
  push_cast [dist_cast] at f1 f2
  unfold sgn
  by_cases h : iR < t2
  · have h' : (iR : ℝ) < t2 := by exact_mod_cast h
    rw [abs_of_neg (by linarith)] at f1 f2
    simp only [h, decide_true, if_true]
    have e : ((iR : ℝ) - t2) * a / 1048576 = -(-(iR - t2) * a / 1048576) := by ring
    rw [e, abs_le]; push_cast; constructor <;> linarith
  · have h' : (t2 : ℝ) ≤ iR := by exact_mod_cast (not_lt.1 h)
    rw [abs_of_nonneg (by linarith)] at f1 f2
    simp only [h, decide_false, Bool.false_eq_true, if_false]
    rw [abs_le]; push_cast; constructor <;> linarith
end
end SigmaFifteen.One
