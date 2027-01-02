import Solutions.Sigma15R.OneSemL
/-! # One far partner: semantics of the program, part M (the integral by the edge) -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace SigmaFifteen.FarR.OneB
open SigmaFourteen SigmaFourteen.Rotlat SigmaFifteen I64 MeasureTheory

theorem lx_z (z : I64 1572864) (y : I64 167772161) (p : I64 1024) : (lx z y p).z = z.z * y.z * p.z := by
  unfold lx; simp only [z_wk, z_mul]

theorem Gd_int_sub (p q : ℕ → ℝ) (x : PQ) {n : Nd} (hn : NdOK n) : IntervalIntegrable (Gd p q x) volume ((n.j0.z : ℝ) / 3072) ((n.j1.z : ℝ) / 3072) := by
  have a : (0 : ℝ) ≤ n.j0.z := by exact_mod_cast hn.j0
  have b : (n.j0.z : ℝ) < n.j1.z := by exact_mod_cast hn.j01
  have d : (n.j1.z : ℝ) ≤ 1024 := by exact_mod_cast hn.j1
  refine (Gd_int p q x).mono_set (Set.uIcc_subset_uIcc ?_ ?_) <;> rw [Set.uIcc_of_le (by norm_num)] <;> constructor <;>
    first | (apply div_nonneg <;> linarith) | (rw [div_le_iff₀ (by norm_num)]; linarith)

theorem tAt_lin (n : Nd) (v : ℝ) : tAt n v = (n.j0.z : ℝ) / 3072 + v * ((n.j1.z : ℝ) - n.j0.z) / 3072 := by unfold tAt; ring

/-- **the integral by the edge value** -/
theorem int_edgeV {k : ℕ} (hk : k < 12) {n : Nd} (hn : NdOK n) {b : Bx} (hx : b.x0.z < b.x1.z) (hy : b.y0.z < b.y1.z) {j : ℕ} (hj : j < 7)
    {Y : I64 193514048585728} (hY0 : 0 ≤ Y.z) {U G1 G2 : ℤ} {up : Bool} {q : R4}
    (h : edgeV n (VF k n).1 (VF k n).2.1 (VF k n).2.2.1 (VF k n).2.2.2 b j Y U G1 G2 up = some q) {x : PQ} (hxb : inBx b x)
    (hD : ∀ u, 0 ≤ u → u ≤ 1 → Gd pS qS (gF k x) (tAt n u) ≤ Y.z / 2 ^ 25) :
    ∫ t in ((n.j0.z : ℝ) / 3072)..((n.j1.z : ℝ) / 3072), Gd pS qS (gF k x) t ≤ bilR b q x / (12 * 2 ^ 34) := by
  unfold edgeV at h
  simp only at h
  split_ifs at h with hok
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨yv, hyv, la, hla, lb, hlb, lc, hlc, ld, hld, hq⟩ := h
  simp only [pure, Option.some.injEq] at hq
  subst hq
  obtain ⟨s1, s2, a1, a2, a3, a4, hbil, rfl⟩ := pt_par hx hy hxb
  rw [hbil]
  simp only [lx_z]
  -- the factor `y ≥ Y / 2^19`
  have ey : yv.z = 2 * (up21 (add Y Y) 184549379 (by decide) (by decide)).z := by
    have := z_cut? hyv
    unfold I64.z; rw [this]
    have k := mul_ok (⟨2, by decide⟩ : I64 2) (up21 (add Y Y) 184549379 (by decide) (by decide)) (by decide)
    simp only at k; rw [k]; rfl
  have hY : (Y.z : ℝ) ≤ 524288 * yv.z := by
    have k := up21_le (add Y Y) 184549379 (by decide) (by decide)
    rw [z_add] at k
    have : (Y.z : ℤ) ≤ 524288 * yv.z := by rw [ey]; omega
    exact_mod_cast this
  -- the lengths
  have hla' := z_ofI? hla; have hlb' := z_ofI? hlb; have hlc' := z_ofI? hlc; have hld' := z_ofI? hld
  set P : ℝ := U + G1 * (2 * s1 - 1) + G2 * (2 * s2 - 1) with hP
  set lamR : ℝ := if up then max 0 (1048576 - P) else max 0 P with hlamR
  have pw0 : (0 : ℝ) < n.pw.z := by rw [hn.pw]; push_cast; have : n.j0.z < n.j1.z := hn.j01
                                    exact_mod_cast sub_pos.2 this
  have hpw : (n.pw.z : ℝ) = n.j1.z - n.j0.z := by rw [hn.pw]; push_cast; ring
  have hlam : lamR ≤ bil s1 s2 la.z lb.z lc.z ld.z := by
    rw [hla', hlb', hlc', hld', lam_eq, lam_eq, lam_eq, lam_eq, hlamR]
    cases up
    · simp only [Bool.false_eq_true, if_false]
      refine le_trans (le_of_eq ?_) (max0_bil a1 a2 a3 a4 _ _ _ _)
      congr 1; simp only [hP, bil]; push_cast; ring
    · simp only [if_true]
      refine le_trans (le_of_eq ?_) (max0_bil a1 a2 a3 a4 _ _ _ _)
      congr 1; simp only [hP, bil]; push_cast; ring
  have lam0 : 0 ≤ lamR := by rw [hlamR]; split_ifs <;> exact le_max_left _ _
  -- the integral
  have hC : ∀ t, (n.j0.z : ℝ) / 3072 < t → t < (n.j1.z : ℝ) / 3072 → Gd pS qS (gF k (cBx b s1 s2)) t ≤ Y.z / 2 ^ 25 := fun t t0 t1 => by
    obtain ⟨u, u0, u1, rfl⟩ := tAt_surj hn t0.le t1.le; exact hD u u0 u1
  have hY0' : (0 : ℝ) ≤ Y.z / 2 ^ 25 := div_nonneg (by exact_mod_cast hY0) (by norm_num)
  have h01 : (n.j0.z : ℝ) / 3072 ≤ (n.j1.z : ℝ) / 3072 := by
    have : (n.j0.z : ℝ) < n.j1.z := by exact_mod_cast hn.j01
    linarith
  have hint : ∫ t in ((n.j0.z : ℝ) / 3072)..((n.j1.z : ℝ) / 3072), Gd pS qS (gF k (cBx b s1 s2)) t ≤ Y.z / 2 ^ 25 * (n.pw.z / 3072 * lamR / 1048576) := by
    have kill : ∀ t, (n.j0.z : ℝ) / 3072 < t → t < (n.j1.z : ℝ) / 3072 → (if up then 1048576 * ((3072 * t - n.j0.z) / n.pw.z) < P else P < 1048576 * ((3072 * t - n.j0.z) / n.pw.z)) →
        Gd pS qS (gF k (cBx b s1 s2)) t ≤ 0 := fun t t0 t1 hs => by
      obtain ⟨u, u0, u1, rfl⟩ := tAt_surj hn t0.le t1.le
      have eu : (3072 * tAt n u - n.j0.z) / n.pw.z = u := by
        have : 3072 * tAt n u - n.j0.z = u * n.pw.z := by rw [tAt_lin, hpw]; ring
        rw [this, mul_div_assoc, div_self pw0.ne', mul_one]
      rw [eu] at hs
      rw [Gd_kill pS qS (edge_kill hk hn b hj hok ⟨a1, a2, a3, a4, u0, u1⟩ hs)]
    cases up
    · have := int_cut_down (τ := tAt n (P / 1048576)) h01 (Gd_int_sub pS qS _ hn) hY0' hC fun t t0 t1 ht => kill t t0 t1 (by
        simp only [Bool.false_eq_true, if_false]
        rw [tAt_lin, ← hpw] at ht
        have h3 : P / 1048576 * n.pw.z < 3072 * t - n.j0.z := by linarith
        have h4 : P / 1048576 < (3072 * t - n.j0.z) / n.pw.z := by rw [lt_div_iff₀ pw0]; linarith
        linarith)
      refine this.trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) hY0')
      rw [tAt_lin, hlamR]; simp only [Bool.false_eq_true, if_false]
      rw [← hpw, show (n.j0.z : ℝ) / 3072 + P / 1048576 * n.pw.z / 3072 - n.j0.z / 3072 = n.pw.z / 3072 / 1048576 * P by ring,
        show n.pw.z / 3072 * max 0 P / 1048576 = n.pw.z / 3072 / 1048576 * max 0 P by ring]
      rw [mul_max_of_nonneg _ _ (by positivity), mul_zero]
    · have := int_cut_up (τ := tAt n (P / 1048576)) h01 (Gd_int_sub pS qS _ hn) hY0' hC fun t t0 t1 ht => kill t t0 t1 (by
        simp only [if_true]
        rw [tAt_lin, ← hpw] at ht
        have h3 : 3072 * t - n.j0.z < P / 1048576 * n.pw.z := by linarith
        have h4 : (3072 * t - n.j0.z) / n.pw.z < P / 1048576 := by rw [div_lt_iff₀ pw0]; linarith
        linarith)
      refine this.trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) hY0')
      rw [tAt_lin, hlamR]; simp only [if_true]
      rw [← hpw, show (n.j1.z : ℝ) / 3072 - ((n.j0.z : ℝ) / 3072 + P / 1048576 * n.pw.z / 3072) = n.pw.z / 3072 / 1048576 * (1048576 - P) by rw [hpw]; ring,
        show n.pw.z / 3072 * max 0 (1048576 - P) / 1048576 = n.pw.z / 3072 / 1048576 * max 0 (1048576 - P) by ring]
      rw [mul_max_of_nonneg _ _ (by positivity), mul_zero]
  refine hint.trans ?_
  have yv0 : (0 : ℝ) ≤ yv.z := by have := hY; linarith [show (0 : ℝ) ≤ Y.z by exact_mod_cast hY0]
  have e : bil s1 s2 ((la.z * yv.z * n.pw.z : ℤ) : ℝ) ((lb.z * yv.z * n.pw.z : ℤ) : ℝ) ((lc.z * yv.z * n.pw.z : ℤ) : ℝ) ((ld.z * yv.z * n.pw.z : ℤ) : ℝ) =
      yv.z * n.pw.z * bil s1 s2 la.z lb.z lc.z ld.z := by push_cast; unfold bil; ring
  rw [e]
  have : (Y.z : ℝ) / 2 ^ 25 * (n.pw.z / 3072 * lamR / 1048576) ≤ (524288 * yv.z) / 2 ^ 25 * (n.pw.z / 3072 * bil s1 s2 la.z lb.z lc.z ld.z / 1048576) := by
    gcongr
  refine this.trans (le_of_eq ?_)
  ring
end SigmaFifteen.FarR.OneB
