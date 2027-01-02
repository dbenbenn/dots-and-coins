import Solutions.Sigma15R.OneNdDef
/-! # One far partner: the constants of the intervals of directions are correct -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.FarR.OneB
open SigmaFourteen SigmaFifteen

/-! ### Rounding -/
theorem cdv_ge (a : ℤ) {b : ℤ} (hb : 0 < b) : (a : ℝ) / b ≤ cdv a b := by
  have h := Int.lt_ediv_add_one_mul_self a hb
  have h' : (a : ℝ) < ((a / b : ℤ) + 1) * b := by exact_mod_cast h
  have b0 : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ b0]; unfold cdv; push_cast; exact h'.le
theorem fdiv_le (a : ℤ) {b : ℤ} (hb : 0 < b) : ((a / b : ℤ) : ℝ) ≤ (a : ℝ) / b := by
  have h : ((a / b : ℤ) : ℝ) * b ≤ a := by exact_mod_cast Int.ediv_mul_le a hb.ne'
  have b0 : (0 : ℝ) < b := by exact_mod_cast hb
  rwa [le_div_iff₀ b0]
theorem lin_mono {a b a' b' u : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 1) (h : a ≤ a') (k : b ≤ b') : lin a b u ≤ lin a' b' u :=
  add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.2 u1)) (mul_le_mul_of_nonneg_left k u0)

/-! ### Values of `w⁻¹` -/
/-- `w` at `j / 3072` -/
def wj (j : ℤ) : ℝ := 1 + 3 * ((j : ℝ) / 3072) ^ 2
theorem wj_pos (j : ℤ) : 0 < wj j := w_pos _
theorem PP_pos (j : ℤ) : 0 < PP j := by unfold PP QQ; nlinarith [mul_self_nonneg j]
theorem PP_eq (j : ℤ) : (PP j : ℝ) = 3145728 * wj j := by unfold PP QQ wj; push_cast; ring
theorem QP (j : ℤ) : (3145728 : ℝ) / PP j = (wj j)⁻¹ := by rw [PP_eq]; have := wj_pos j; field_simp

/-- the place `u` -/
def tu (j0 j1 : ℤ) (u : ℝ) : ℝ := ((j0 : ℝ) + u * (j1 - j0)) / 3072
theorem tu_eq (j0 j1 : ℤ) (u : ℝ) : tu j0 j1 u = (j0 : ℝ) / 3072 + u * ((j1 : ℝ) / 3072 - (j0 : ℝ) / 3072) := by unfold tu; ring

section
variable {j0 j1 d jj : ℤ} (h0 : 0 ≤ j0) (hd : 0 < d) (h1 : j1 = j0 + d) (hj : jj = j0 + j1) (hM : j1 ≤ 1024) {u : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 1)
include h0 hd h1 hM u0 u1
theorem tu_mem : 0 ≤ tu j0 j1 u ∧ tu j0 j1 u ≤ 1 / 3 := by
  have a : (0 : ℝ) ≤ j0 := by exact_mod_cast h0
  have b : (j1 : ℝ) ≤ 1024 := by exact_mod_cast hM
  have c : (0 : ℝ) < d := by exact_mod_cast hd
  have e : (j1 : ℝ) = j0 + d := by exact_mod_cast h1
  unfold tu; constructor
  · rw [e]; have := mul_nonneg u0 c.le; apply div_nonneg _ (by norm_num); linarith
  · have := mul_le_mul_of_nonneg_right u1 c.le
    rw [div_le_iff₀ (by norm_num)]; rw [e] at b ⊢; linarith
/-- the chord -/
theorem chord : lin (wj j0)⁻¹ (wj j1)⁻¹ u ≤ (1 + 3 * tu j0 j1 u ^ 2)⁻¹ := by
  have a : (0 : ℝ) ≤ j0 := by exact_mod_cast h0
  have b : (j1 : ℝ) ≤ 1024 := by exact_mod_cast hM
  have c : (j0 : ℝ) ≤ j1 := by exact_mod_cast (by omega : j0 ≤ j1)
  rw [tu_eq]; exact inv_chord (div_nonneg a (by norm_num)) (by linarith) (by linarith) u0 u1
include hj
/-- the tangent at the middle -/
theorem tang : (1 + 3 * tu j0 j1 u ^ 2)⁻¹ ≤ lin (tn jj d 1 / (4 * QQ + jj * jj : ℤ) ^ 2) (tn jj d (-1) / (4 * QQ + jj * jj : ℤ) ^ 2) u := by
  have m := tu_mem h0 hd h1 hM u0 u1
  have a : (0 : ℝ) ≤ j0 := by exact_mod_cast h0
  have b : (j1 : ℝ) ≤ 1024 := by exact_mod_cast hM
  have c : (0 : ℝ) < d := by exact_mod_cast hd
  have e : (j1 : ℝ) = j0 + d := by exact_mod_cast h1
  have e' : (jj : ℝ) = 2 * j0 + d := by rw [hj, h1]; push_cast; ring
  refine (inv_tan m.1 m.2 (m := (jj : ℝ) / 6144) (div_nonneg (by linarith) (by norm_num)) (by linarith)).trans_eq ?_
  have w : (0 : ℝ) < 12582912 + (jj : ℝ) * jj := by nlinarith [mul_self_nonneg (jj : ℝ)]
  have w' : 1 + 3 * ((jj : ℝ) / 6144) ^ 2 = (12582912 + (jj : ℝ) * jj) / 12582912 := by ring
  have td : tu j0 j1 u - (jj : ℝ) / 6144 = (2 * u - 1) * d / 6144 := by unfold tu; rw [e, e']; ring
  rw [w', td]; unfold lin tn QQ; push_cast
  field_simp; ring
end

/-! ### The lines -/
section
variable {j0 j1 d jj : ℤ} (h0 : 0 ≤ j0) (hd : 0 < d) (h1 : j1 = j0 + d) (hj : jj = j0 + j1) (hM : j1 ≤ 1024) {u : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 1)

theorem Pm_pos (jj : ℤ) : 0 < 4 * QQ + jj * jj := by unfold QQ; nlinarith [mul_self_nonneg jj]
/-- the tangent, rounded -/
theorem cT (jj d s b : ℤ) : (b : ℝ) / 36 * (tn jj d s / (4 * QQ + jj * jj : ℤ) ^ 2) * 2 ^ 45 ≤
    cdv (b * tn jj d s * 35184372088832) (36 * ((4 * QQ + jj * jj) * (4 * QQ + jj * jj))) := by
  have p := Pm_pos jj
  refine le_trans (le_of_eq ?_) (cdv_ge _ (by positivity))
  have p' : ((4 * QQ + jj * jj : ℤ) : ℝ) ≠ 0 := by exact_mod_cast p.ne'
  rw [Int.cast_mul (36 : ℤ), Int.cast_mul (4 * QQ + jj * jj)]
  generalize ((4 * QQ + jj * jj : ℤ) : ℝ) = P at *
  push_cast; field_simp; norm_num
theorem cT' (jj d s : ℤ) : (tn jj d s / (4 * QQ + jj * jj : ℤ) ^ 2 : ℝ) * 2 ^ 45 ≤
    cdv (tn jj d s * 35184372088832) ((4 * QQ + jj * jj) * (4 * QQ + jj * jj)) := by
  have p := Pm_pos jj
  refine le_trans (le_of_eq ?_) (cdv_ge _ (by positivity))
  have p' : ((4 * QQ + jj * jj : ℤ) : ℝ) ≠ 0 := by exact_mod_cast p.ne'
  rw [Int.cast_mul (4 * QQ + jj * jj)]
  generalize ((4 * QQ + jj * jj : ℤ) : ℝ) = P at *
  push_cast; field_simp; norm_num
/-- `b / (36 w)` at an end, rounded down -/
theorem cB (j b N : ℤ) : ((b * QQ * N / (36 * PP j) : ℤ) : ℝ) ≤ (b : ℝ) / 36 * (wj j)⁻¹ * N := by
  have p := PP_pos j
  refine (fdiv_le _ (by positivity)).trans_eq ?_
  rw [← QP]; have p' : (PP j : ℝ) ≠ 0 := by exact_mod_cast p.ne'
  unfold QQ; push_cast; field_simp
theorem cQ (j : ℤ) : ((QQ * 35184372088832 / PP j : ℤ) : ℝ) ≤ (wj j)⁻¹ * 2 ^ 45 := by
  have p := PP_pos j
  refine (fdiv_le _ p).trans_eq ?_
  rw [← QP]; have p' : (PP j : ℝ) ≠ 0 := by exact_mod_cast p.ne'
  unfold QQ; push_cast; field_simp; norm_num

include h0 hd h1 hj hM u0 u1
theorem lineT : (1 + 3 * tu j0 j1 u ^ 2)⁻¹ * 2 ^ 45 ≤ lin (cdv (tn jj d 1 * 35184372088832) ((4 * QQ + jj * jj) * (4 * QQ + jj * jj)))
    (cdv (tn jj d (-1) * 35184372088832) ((4 * QQ + jj * jj) * (4 * QQ + jj * jj))) u := by
  refine le_trans ?_ (lin_mono u0 u1 (cT' jj d 1) (cT' jj d (-1)))
  have := mul_le_mul_of_nonneg_right (tang h0 hd h1 hj hM u0 u1) (by positivity : (0 : ℝ) ≤ 2 ^ 45)
  refine this.trans_eq ?_; unfold lin; ring
theorem lineB {b : ℤ} (hb : 0 ≤ b) : (b : ℝ) / 36 * (1 + 3 * tu j0 j1 u ^ 2)⁻¹ * 2 ^ 45 ≤
    lin (cdv (b * tn jj d 1 * 35184372088832) (36 * ((4 * QQ + jj * jj) * (4 * QQ + jj * jj))))
    (cdv (b * tn jj d (-1) * 35184372088832) (36 * ((4 * QQ + jj * jj) * (4 * QQ + jj * jj)))) u := by
  have b0 : (0 : ℝ) ≤ b := by exact_mod_cast hb
  refine le_trans ?_ (lin_mono u0 u1 (cT jj d 1 b) (cT jj d (-1) b))
  have := mul_le_mul_of_nonneg_left (tang h0 hd h1 hj hM u0 u1) (by positivity : (0 : ℝ) ≤ (b : ℝ) / 36 * 2 ^ 45)
  refine le_trans (le_of_eq ?_) (this.trans_eq ?_)
  · ring
  · unfold lin; ring
theorem lineE {b : ℤ} (hb : 0 ≤ b) : min ((b : ℝ) / 36 * (1 + 3 * tu j0 j1 u ^ 2)⁻¹) 1 * 2 ^ 45 ≤ lin (eN jj d 1 b) (eN jj d (-1) b) u := by
  unfold eN; dsimp only; split_ifs
  · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq ?_
    unfold lin; push_cast; ring
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (lineB h0 hd h1 hj hM u0 u1 hb)
theorem lineG {b : ℤ} (hb : 0 ≤ b) : -max 0 (min (((b : ℝ) + 1) / 36 * (1 + 3 * tu j0 j1 u ^ 2)⁻¹) 1 - (b : ℝ) / 36 * (1 + 3 * tu j0 j1 u ^ 2)⁻¹) * 2 ^ 45 ≤
    lin (gp jj d j0 j1 b).1 (gp jj d j0 j1 b).2 u := by
  unfold gp; dsimp only; split_ifs
  · have A := lineB h0 hd h1 hj hM u0 u1 hb
    have C := chord h0 hd h1 hM u0 u1
    have b0 : (0 : ℝ) ≤ b := by exact_mod_cast hb
    have k : ∀ j : ℤ, ((min ((b + 1) * QQ * 35184372088832 / (36 * PP j)) 35184372088832 : ℤ) : ℝ) ≤ min (((b : ℝ) + 1) / 36 * (wj j)⁻¹) 1 * 2 ^ 45 := fun j => by
      have e := cB j (b + 1) 35184372088832
      rw [Int.cast_min, min_mul_of_nonneg _ _ (by positivity)]
      refine min_le_min (e.trans_eq (by push_cast; norm_num)) (by norm_num)
    have K := lin_mono u0 u1 (k j0) (k j1)
    have L : lin (min (((b : ℝ) + 1) / 36 * (wj j0)⁻¹) 1 * 2 ^ 45) (min (((b : ℝ) + 1) / 36 * (wj j1)⁻¹) 1 * 2 ^ 45) u ≤ min (((b : ℝ) + 1) / 36 * (1 + 3 * tu j0 j1 u ^ 2)⁻¹) 1 * 2 ^ 45 := by
      rw [min_mul_of_nonneg (((b : ℝ) + 1) / 36 * (1 + 3 * tu j0 j1 u ^ 2)⁻¹) 1 (by positivity)]
      refine le_min ?_ ?_
      · refine (lin_mono u0 u1 (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))).trans ?_
        have := mul_le_mul_of_nonneg_left C (by positivity : (0 : ℝ) ≤ ((b : ℝ) + 1) / 36 * 2 ^ 45)
        refine le_trans (le_of_eq ?_) (this.trans_eq ?_)
        · unfold lin; ring
        · ring
      · refine (lin_mono u0 u1 (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)) (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))).trans_eq ?_
        unfold lin; ring
    have M := le_max_right (0 : ℝ) (min (((b : ℝ) + 1) / 36 * (1 + 3 * tu j0 j1 u ^ 2)⁻¹) 1 - (b : ℝ) / 36 * (1 + 3 * tu j0 j1 u ^ 2)⁻¹)
    have M' := mul_le_mul_of_nonneg_right M (by positivity : (0 : ℝ) ≤ 2 ^ 45)
    have S := K.trans L
    unfold gz; dsimp only; rw [Int.cast_sub, Int.cast_sub]
    unfold lin at A S ⊢; linarith
  · have := le_max_left (0 : ℝ) (min (((b : ℝ) + 1) / 36 * (1 + 3 * tu j0 j1 u ^ 2)⁻¹) 1 - (b : ℝ) / 36 * (1 + 3 * tu j0 j1 u ^ 2)⁻¹)
    unfold lin; push_cast; linarith
end

theorem rN_ok (j : ℤ) : 0 ≤ rN j ∧ wj j ≤ ((rN j : ℝ) / 2 ^ 20) ^ 2 := by
  unfold rN; refine ⟨by positivity, ?_⟩
  have p := PP_pos j
  set a : ℤ := 1099511627776 * PP j / QQ with ha
  have a0 : 0 ≤ a := Int.ediv_nonneg (by positivity) (by unfold QQ; norm_num)
  have h1 : (1099511627776 * PP j : ℝ) < (a + 1) * 3145728 := by
    have := Int.lt_ediv_add_one_mul_self (1099511627776 * PP j) (b := QQ) (by unfold QQ; norm_num)
    rw [← ha] at this; unfold QQ at this; exact_mod_cast this
  have h2 : a + 1 ≤ ((Nat.sqrt a.toNat : ℤ) + 1) * ((Nat.sqrt a.toNat : ℤ) + 1) := by
    have := Nat.lt_succ_sqrt a.toNat
    have k : (a.toNat : ℤ) = a := Int.toNat_of_nonneg a0
    rw [← k]; exact_mod_cast this
  have h2' : (a : ℝ) + 1 ≤ ((Nat.sqrt a.toNat : ℤ) + 1) * ((Nat.sqrt a.toNat : ℤ) + 1) := by exact_mod_cast h2
  rw [PP_eq] at h1
  rw [div_pow, le_div_iff₀ (by positivity)]; push_cast at h2' ⊢; nlinarith

theorem hl_eq (w : ℝ) (l : ℕ) : hl w l = max 0 (min ((((36 + l : ℤ) : ℝ) + 1) / 36 * w⁻¹) 1 - ((36 + l : ℤ) : ℝ) / 36 * w⁻¹) := by
  unfold hl b1; push_cast; congr 3
  · rw [div_eq_mul_inv]; ring
  · rw [div_eq_mul_inv]; ring

theorem of_bind {N : ℕ} {hN} {z : ℤ} {α : Type} {k : I64 N → Option α} {n : α} (h : (I64.ofI? N hN z >>= k) = some n) : ∃ x : I64 N, x.z = z ∧ k x = some n := by
  obtain ⟨x, h1, h2⟩ := Option.bind_eq_some_iff.1 h; exact ⟨x, I64.z_ofI? h1, h2⟩

theorem mkNd_ok {f i : ℕ} (hr : i * 2 ^ f + 2 ^ f ≤ 1024) {n : Nd} (h : mkNd f i = some n) :
    NdOK n ∧ n.j0.z = (i * 2 ^ f : ℕ) ∧ n.j1.z = ((i + 1) * 2 ^ f : ℕ) := by
  dsimp only [mkNd] at h
  obtain ⟨j0', h1, h⟩ := of_bind h
  obtain ⟨j1', h2, h⟩ := of_bind h
  replace h := of_bind h; obtain ⟨pw, h3, h⟩ := h
  replace h := of_bind h; obtain ⟨r0, h4, h⟩ := h
  replace h := of_bind h; obtain ⟨r1, h5, h⟩ := h
  replace h := of_bind h; obtain ⟨e10, h6, h⟩ := h
  replace h := of_bind h; obtain ⟨e11, h7, h⟩ := h
  replace h := of_bind h; obtain ⟨e20, h8, h⟩ := h
  replace h := of_bind h; obtain ⟨e21, h9, h⟩ := h
  replace h := of_bind h; obtain ⟨q0, h10, h⟩ := h
  replace h := of_bind h; obtain ⟨q1, h11, h⟩ := h
  replace h := of_bind h; obtain ⟨t0, h12, h⟩ := h
  replace h := of_bind h; obtain ⟨t1, h13, h⟩ := h
  replace h := of_bind h; obtain ⟨g0, h14, h⟩ := h
  replace h := of_bind h; obtain ⟨g1, h15, h⟩ := h
  replace h := of_bind h; obtain ⟨b00, h16, h⟩ := h
  replace h := of_bind h; obtain ⟨b01, h17, h⟩ := h
  replace h := of_bind h; obtain ⟨b10, h18, h⟩ := h
  replace h := of_bind h; obtain ⟨b11, h19, h⟩ := h
  replace h := of_bind h; obtain ⟨b20, h20, h⟩ := h
  replace h := of_bind h; obtain ⟨b21, h21, h⟩ := h
  replace h := of_bind h; obtain ⟨f0, h22, h⟩ := h
  replace h := of_bind h; obtain ⟨f1, h23, h⟩ := h
  replace h := Option.some.inj h; subst h
  have hd : (0 : ℤ) < 2 ^ f := by positivity
  have hi : (0 : ℤ) ≤ (i : ℤ) * 2 ^ f := by positivity
  have hM : (i : ℤ) * 2 ^ f + 2 ^ f ≤ 1024 := by exact_mod_cast hr
  refine ⟨?_, by rw [h1]; push_cast; rfl, by rw [h2]; push_cast; ring⟩
  generalize (2 : ℤ) ^ f = d at *
  generalize (i : ℤ) * d = J0 at *
  generalize hJ : J0 + d = J1 at *
  generalize hj : J0 + J1 = jj at *
  replace hJ := hJ.symm; replace hj := hj.symm
  have ht : ∀ u : ℝ, ((J0 : ℝ) + u * (J1 - J0)) / 3072 = tu J0 J1 u := fun u => rfl
  have E : ∀ (b : ℤ) (x : ℝ), 0 ≤ b → x = (b : ℝ) / 36 → ∀ u : ℝ, 0 ≤ u → u ≤ 1 → min (x / (1 + 3 * tu J0 J1 u ^ 2)) 1 * 2 ^ 45 ≤ lin (eN jj d 1 b) (eN jj d (-1) b) u := by
    intro b x hb hx u u0 u1; rw [hx, div_eq_mul_inv]; exact lineE hi hd hJ hj hM u0 u1 hb
  have B : ∀ (j : ℤ) (l : ℕ), ((((36 + l : ℤ)) * QQ * 1099511627776 / (36 * PP j) : ℤ) : ℝ) / 2 ^ 40 ≤ b1 (1 + 3 * ((j : ℝ) / 3072) ^ 2) l := by
    intro j l
    rw [div_le_iff₀ (by positivity)]
    refine (cB j (36 + l) 1099511627776).trans_eq ?_
    unfold b1 wj; rw [div_eq_mul_inv]; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [tAt, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, ht]
  · exact hi
  · omega
  · exact hM
  · omega
  · exact rN_ok J0
  · exact rN_ok J1
  · intro u u0 u1; rw [le_div_iff₀ (by positivity)]; exact E 38 _ (by norm_num) (by norm_num) u u0 u1
  · intro u u0 u1; rw [le_div_iff₀ (by positivity)]; exact E 39 _ (by norm_num) (by norm_num) u u0 u1
  · intro u u0 u1; rw [div_le_iff₀ (by positivity), one_div]
    refine (lin_mono u0 u1 (cQ J0) (cQ J1)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (chord hi hd hJ hM u0 u1) (by positivity))
    unfold lin; ring
  · intro u u0 u1; rw [le_div_iff₀ (by positivity), one_div]; exact lineT hi hd hJ hj hM u0 u1
  · intro u u0 u1
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hl_eq, hl_eq, hl_eq]
    have G0 := lineG hi hd hJ hj hM u0 u1 (b := 36 + (0 : ℕ)) (by norm_num)
    have G1 := lineG hi hd hJ hj hM u0 u1 (b := 36 + (1 : ℕ)) (by norm_num)
    have G2 := lineG hi hd hJ hj hM u0 u1 (b := 36 + (2 : ℕ)) (by norm_num)
    have c := fun a : ℤ => cdv_ge a (b := 2097152) (by norm_num)
    refine le_trans ?_ (div_le_div_of_nonneg_right (lin_mono u0 u1 (c _) (c _)) (by positivity))
    rw [le_div_iff₀ (by positivity)]
    generalize max (0 : ℝ) _ = x0 at *
    generalize max (0 : ℝ) _ = x1 at *
    generalize max (0 : ℝ) _ = x2 at *
    norm_num [La] at G0 G1 G2 ⊢
    unfold lin at *; linarith
  · exact ⟨B J0 0, B J1 0⟩
  · exact ⟨B J0 1, B J1 1⟩
  · exact ⟨B J0 2, B J1 2⟩
  · intro u u0 u1
    have c := fun a : ℤ => cdv_ge a (b := 32) (by norm_num)
    refine le_trans ?_ (div_le_div_of_nonneg_right (lin_mono u0 u1 (c _) (c _)) (by positivity))
    have := E 39 (1 + 3 / 36) (by norm_num) (by norm_num) u u0 u1
    rw [le_div_iff₀ (by positivity)]
    unfold lin at *; push_cast; linarith

theorem mkNd_some : ∀ id : Fin 2048, id.1 = 0 ∨ (mkNd (10 - Nat.log2 id) (id - 2 ^ Nat.log2 id)).isSome = true := by native_decide

theorem mkTab_ok : heapOK mkTab := by
  intro id h1 h2
  have e : mkTab.getD id none = mkNd (10 - Nat.log2 id) (id - 2 ^ Nat.log2 id) := by
    unfold mkTab; rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dif_pos h2]
    simp only [Option.getD_some]; rw [if_neg (by omega)]
  have k := (mkNd_some ⟨id, h2⟩).resolve_left (by simp only; omega)
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 k
  refine ⟨n, e.trans hn, mkNd_ok ?_ hn⟩
  have a := Nat.log2_self_le (n := id) (by omega)
  have b := Nat.lt_log2_self (n := id)
  have l : Nat.log2 id < 11 := (Nat.log2_lt (by omega)).2 h2
  generalize Nat.log2 id = L at *
  interval_cases L <;> simp only [Nat.reducePow, Nat.reduceAdd, Nat.reduceSub] at * <;> omega
end SigmaFifteen.FarR.OneB
#print axioms SigmaFifteen.FarR.OneB.mkTab_ok
