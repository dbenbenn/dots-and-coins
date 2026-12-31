import Solutions.Sigma15.TriB5
/-! # Thin triangles: the window of the angle between the long sides -/
set_option autoImplicit false
namespace SigmaFifteen.Tri
open Real SigmaFourteen

/-- the angles of a triangle -/
theorem geom {x y z : ℝ} (h0 : 0 < z) (h1 : z ≤ y) (h2 : y ≤ x) (h3 : x ≤ y + z) {α β γ : ℝ} (hα : α = arccos (PartB.cosl x y z))
    (hβ : β = arccos (PartB.cosl x z y)) (hγ : γ = arccos (PartB.cosl y z x)) :
    α ∈ Set.Icc 0 (π / 2) ∧ 0 ≤ β ∧ β < π / 2 ∧ y * sin α = z * sin β ∧ γ = π - α - β ∧ x = y * cos α + z * cos β := by
  have hy := h0.trans_le h1
  have hx := hy.trans_le h2
  obtain ⟨A1, A2, A3⟩ := angle hx hy h0.le h3 (by linarith) (by linarith)
  obtain ⟨B1, B2, B3⟩ := angle hx h0 hy.le (by linarith) (by linarith) (by linarith)
  rw [← hα] at A1 A2 A3; rw [← hβ] at B1 B2 B3
  have a0 : 0 ≤ PartB.cosl x y z := div_nonneg (by nlinarith) (by positivity)
  have b0 : 0 < PartB.cosl x z y := div_pos (by nlinarith) (by positivity)
  have ha : α ≤ π / 2 := by rw [hα]; exact arccos_le_pi_div_two.2 a0
  have hb : β < π / 2 := by rw [hβ]; exact arccos_lt_pi_div_two.2 b0
  have sa := sin_nonneg_of_mem_Icc A1; have sb := sin_nonneg_of_mem_Icc B1
  have ca : 2 * x * (y * cos α) = x ^ 2 + y ^ 2 - z ^ 2 := by unfold Law at A3; linarith
  have cb : 2 * x * (z * cos β) = x ^ 2 + z ^ 2 - y ^ 2 := by unfold Law at B3; linarith
  have e : x = y * cos α + z * cos β := by
    have : 2 * x * x = 2 * x * (y * cos α + z * cos β) := by linarith
    exact mul_left_cancel₀ (by positivity) this
  have hs : y * sin α = z * sin β := by
    have q : (y * sin α) ^ 2 = (z * sin β) ^ 2 := by
      rw [mul_pow, mul_pow, sin_sq, sin_sq]
      have : (y * cos α - z * cos β) * x = y ^ 2 - z ^ 2 := by linarith
      rw [e] at this
      linarith
    exact (pow_left_inj₀ (by positivity) (by positivity) (by norm_num)).1 q
  refine ⟨⟨A1.1, ha⟩, B1.1, hb, hs, ?_, e⟩
  have cg : cos (π - α - β) = PartB.cosl y z x := by
    rw [show π - α - β = π - (α + β) by ring, cos_pi_sub, cos_add]
    unfold PartB.cosl
    rw [eq_div_iff (by positivity)]
    have p : (y * sin α) * (z * sin β) = (y * sin α) ^ 2 := by rw [← hs]; ring
    have p' : (y * sin α) * (z * sin β) = (z * sin β) ^ 2 := by rw [hs]; ring
    rw [mul_pow, sin_sq] at p p'
    have : x ^ 2 = (y * cos α + z * cos β) ^ 2 := by rw [← e]
    linarith
  rw [hγ, ← cg, arccos_cos (by linarith [A1.1]) (by linarith [A1.1, B1.1])]

section
variable {D : Dat} (hC : D.CosOK)
include hC
omit hC in
theorem cos_half {t : ℕ} (h : t ≤ 512) : cos (((512 - t : ℕ) : ℝ) * π / 1024) = sin (t * st) := by
  rw [← cos_pi_div_two_sub]; congr 1; rw [Nat.cast_sub h]; unfold st; push_cast; ring
omit hC in
theorem half_mem {t : ℕ} (h : t ≤ 512) : 0 ≤ (t : ℝ) * st ∧ (t : ℝ) * st ≤ π / 2 := by
  have h' : (t : ℝ) ≤ 512 := by exact_mod_cast h
  refine ⟨mul_nonneg (Nat.cast_nonneg _) st_pos.le, ?_⟩
  unfold st; have := pi_pos; rw [mul_div_assoc', div_le_iff₀ (by norm_num)]; nlinarith
theorem sH_ok {t : ℕ} (h : t ≤ 512) : 2 ^ 20 * sin (t * st) ≤ D.sH t := by
  have := hC.cosL (512 - t) (by omega)
  rw [cos_half h] at this
  refine le_trans ?_ (sub_safe _ _)
  push_cast; linarith
theorem sL_ok {t : ℕ} (h : t ≤ 512) : (D.sL t : ℝ) ≤ 2 ^ 20 * sin (t * st) := by
  have := hC.cosU (512 - t) (by omega)
  rw [cos_half h] at this
  unfold Dat.sL
  rcases le_total (D.C[512 - t]!) 1048576 with c | c
  · push_cast [Nat.cast_sub c]; linarith
  · rw [Nat.sub_eq_zero_of_le c]
    have := sin_nonneg_of_nonneg_of_le_pi (half_mem h).1 (by linarith [(half_mem h).2, pi_pos])
    push_cast; positivity
omit hC in
theorem sin_cmp {y a b : ℝ} (hy : 0 < y) (ha : -(π / 2) ≤ a) (hb : b ≤ π / 2) (ha' : a ≤ π / 2) (hb' : -(π / 2) ≤ b) (h : y * sin a ≤ y * sin b) : a ≤ b := by
  have := le_of_mul_le_mul_left h hy
  exact (strictMonoOn_sin.le_iff_le ⟨ha, ha'⟩ ⟨hb', hb⟩).1 this
theorem wup_ok {a b : ℕ} {y v α : ℝ} (hy : 0 < y) (hb : (b : ℝ) ≤ y) (hv : 2 ^ 20 * v ≤ a) (hα : α ∈ Set.Icc 0 (π / 2)) (h : y * sin α = v) :
    ∀ k w s : ℕ, w ≤ 512 → D.wup a b k w s ≤ 512 ∧ α ≤ (D.wup a b k w s : ℕ) * st
  | 0, w, s, _ => ⟨le_rfl, hα.2.trans (le_of_eq (by simp only [Dat.wup]; unfold st; push_cast; ring))⟩
  | k + 1, w, s, hw => by
    rw [Dat.wup]
    split_ifs with c
    · refine ⟨hw, ?_⟩
      have c' : (a : ℝ) ≤ b * D.sL w := by exact_mod_cast Nat.ble_eq.mp c
      have m := half_mem hw
      have s0 := sL_ok hC hw
      have s1 : (0 : ℝ) ≤ sin (w * st) := sin_nonneg_of_nonneg_of_le_pi m.1 (by linarith [pi_pos])
      have p := pi_pos
      refine sin_cmp hy (by linarith [hα.1]) m.2 hα.2 (by linarith) ?_
      have : (b : ℝ) * D.sL w ≤ y * (2 ^ 20 * sin (w * st)) := mul_le_mul hb s0 (Nat.cast_nonneg _) hy.le
      linarith
    · exact wup_ok hy hb hv hα h k _ _ (by omega)
theorem wdn_ok {a b : ℕ} {y v α : ℝ} (hy : 0 < y) (hb : y ≤ b) (hv : (a : ℝ) ≤ 2 ^ 20 * v) (hα : α ∈ Set.Icc 0 (π / 2)) (h : y * sin α = v) :
    ∀ k w s : ℕ, w ≤ 512 → D.wdn a b k w s ≤ 512 ∧ (D.wdn a b k w s : ℕ) * st ≤ α
  | 0, w, s, _ => by simp only [Dat.wdn]; exact ⟨by norm_num, by simpa using hα.1⟩
  | k + 1, w, s, hw => by
    rw [Dat.wdn]
    split_ifs with c0 c
    · exact ⟨by norm_num, by simpa using hα.1⟩
    · refine ⟨hw, ?_⟩
      have c' : (b : ℝ) * D.sH w ≤ a := by exact_mod_cast Nat.ble_eq.mp c
      have m := half_mem hw
      have s0 := sH_ok hC hw
      have s1 : (0 : ℝ) ≤ sin (w * st) := sin_nonneg_of_nonneg_of_le_pi m.1 (by linarith [pi_pos])
      have p := pi_pos
      refine sin_cmp hy (by linarith) hα.2 m.2 (by linarith [hα.1]) ?_
      have : y * (2 ^ 20 * sin (w * st)) ≤ (b : ℝ) * D.sH w := mul_le_mul hb s0 (by positivity) (hy.le.trans hb)
      linarith
    · exact wdn_ok hy hb hv hα h k _ _ (by omega)
end

/-- the difference of the long sides from below -/
theorem diff_ge {x y z x0 z0 z1 c C : ℝ} (hx0 : 0 < x0) (hx : x0 ≤ x) (hy : 0 < y) (hz : 0 < z) (hz0 : z0 ≤ z) (hz1 : z ≤ z1) (hyx : y ≤ x) (hl : y ^ 2 = x ^ 2 + z ^ 2 - 2 * x * z * C) (hc : c ≤ C) :
    min (z0 * c - z0 ^ 2 / (2 * x0)) (z1 * c - z1 ^ 2 / (2 * x0)) ≤ x - y := by
  have hx' := hx0.trans_le hx
  have a : z * c - z ^ 2 / (2 * x0) ≤ x - y := by
    have h1 : z ^ 2 / (2 * x) ≤ z ^ 2 / (2 * x0) := by gcongr
    have h2 : z * C - z ^ 2 / (2 * x) ≤ x - y := by
      have : z ^ 2 / (2 * x) = (y ^ 2 - x ^ 2) / (2 * x) + z * C := by rw [hl]; field_simp; ring
      rw [this]
      have : (y ^ 2 - x ^ 2) / (2 * x) = (y - x) + (y - x) ^ 2 / (2 * x) := by field_simp; ring
      have : 0 ≤ (y - x) ^ 2 / (2 * x) := by positivity
      linarith
    have h3 := mul_le_mul_of_nonneg_left hc hz.le
    linarith
  refine le_trans ?_ a
  by_contra h
  rw [not_le, lt_min_iff] at h
  obtain ⟨h1, h2⟩ := h
  -- concave
  have k1 : (z - z0) * (c - (z + z0) / (2 * x0)) < 0 := by
    have : (z - z0) * (c - (z + z0) / (2 * x0)) = (z * c - z ^ 2 / (2 * x0)) - (z0 * c - z0 ^ 2 / (2 * x0)) := by field_simp; ring
    linarith
  have k2 : 0 < (z1 - z) * (c - (z1 + z) / (2 * x0)) := by
    have : (z1 - z) * (c - (z1 + z) / (2 * x0)) = (z1 * c - z1 ^ 2 / (2 * x0)) - (z * c - z ^ 2 / (2 * x0)) := by field_simp; ring
    linarith
  have j1 : c - (z + z0) / (2 * x0) < 0 := neg_of_mul_neg_right k1 (by linarith)
  have j2 : 0 < c - (z1 + z) / (2 * x0) := by
    by_contra q
    linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ z1 - z) (not_lt.1 q)]
  have : (z + z0) / (2 * x0) ≤ (z1 + z) / (2 * x0) := by gcongr
  linarith
end SigmaFifteen.Tri
