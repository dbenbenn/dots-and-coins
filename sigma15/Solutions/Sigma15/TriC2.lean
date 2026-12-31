import Solutions.Sigma15.TriC1
/-! # Thin triangles: `Dat.win` -/
set_option autoImplicit false
namespace SigmaFifteen.Tri
open Real SigmaFourteen

section
variable {D : Dat} {n : ℕ} {c : PartB.Cert} {C0 : ℝ} {S : ℝ → ℝ} {T : ℝ → ℝ → ℝ → ℝ} (H : D.OK n c C0 S T)
include H
theorem cos_ge {t : ℕ} {β : ℝ} (ht : t ≤ 512) (h0 : 0 ≤ β) (h : β ≤ t * st) : ((1048576 - D.C[t]! : ℕ) : ℝ) ≤ 2 ^ 20 * cos β := by
  have m := half_mem ht
  have a : cos (t * st) ≤ cos β := cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [m.2, pi_pos]) h
  have b := H.cosU t (by omega)
  rw [st_mul] at b
  rcases le_total (D.C[t]!) 1048576 with c | c
  · push_cast [Nat.cast_sub c]; linarith
  · rw [Nat.sub_eq_zero_of_le c]
    have := cos_nonneg_of_mem_Icc (x := β) ⟨by linarith [pi_pos], h.trans m.2⟩
    push_cast; positivity
theorem cos_le' {t : ℕ} {β : ℝ} (ht : t ≤ 512) (h0 : (t : ℝ) * st ≤ β) (h : β ≤ π) : 2 ^ 20 * cos β ≤ ((1048577 - D.C[t]! : ℕ) : ℝ) := by
  have a : cos β ≤ cos (t * st) := cos_le_cos_of_nonneg_of_le_pi (half_mem ht).1 h h0
  have b := H.cosL t (by omega)
  rw [st_mul] at b
  refine le_trans ?_ (sub_safe _ _)
  push_cast; linarith
omit H in
theorem div_le_nat (a b : ℕ) : ((a / b : ℕ) : ℝ) ≤ a / b := Nat.cast_div_le
omit H in
theorem lt_div_nat (a : ℕ) {b : ℕ} (h : 0 < b) : (a : ℝ) / b < (a / b : ℕ) + 1 := by
  rw [div_lt_iff₀ (by exact_mod_cast h)]
  exact_mod_cast (by rw [mul_comm]; exact Nat.lt_mul_div_succ a h : a < (a / b + 1) * b)

theorem win_ok {b : Tb} (hI : b.I.good D.m) (hJ : b.J.good D.m) (hK : b.K.good D.m) (hpos : 0 < D.pt b.I 0) (ht : b.t1 ≤ 512) (ht' : b.t0 ≤ b.t1) {s t u x y z α β : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hs' : t ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hx : x = D.at b.I.i (b.I.pl s)) (hy : y = D.at b.J.i (b.J.pl t)) (hz : z = D.at b.K.i (b.K.pl u)) (h0 : 0 < z) (h1 : z ≤ y) (h2 : y ≤ x) (h3 : x ≤ y + z)
    (hα : α = arccos (PartB.cosl x y z)) (hβ : β = arccos (PartB.cosl x z y)) (b0 : b.t0 * st ≤ β) (b1 : β < b.t1 * st) :
    ∃ w, D.win b = some w ∧ w.w1 ≤ 512 ∧ w.w0 < w.w1 ∧ w.w0 * st ≤ α ∧ α ≤ w.w1 * st ∧ (w.d0 : ℝ) ≤ 2 ^ 40 * (x - y) ∧ 2 ^ 40 * (x - y) ≤ w.d1 := by
  have hy0 := h0.trans_le h1
  have hx0 := hy0.trans_le h2
  have ex := H.pt_mem hI hs; have ey := H.pt_mem hJ hs'; have ez := H.pt_mem hK hu
  have mI := H.pt_mono hI
  have qx := D.pt_s hI s; have qz := D.pt_s hK u
  rw [← hx] at ex qx; rw [← hy] at ey; rw [← hz] at ez qz
  obtain ⟨gα, gβ, gβ', gs, -, ge⟩ := geom h0 h1 h2 h3 hα hβ rfl
  obtain ⟨-, -, L⟩ := angle hx0 h0 hy0.le (by linarith) (by linarith) (by linarith)
  rw [← hβ] at L
  have hp := pi_pos
  have hst := st_pos
  -- the box with scaled sides
  generalize hX : 2 ^ 40 * x = X at *; generalize hY : 2 ^ 40 * y = Y at *; generalize hZ : 2 ^ 40 * z = Z at *
  have X0 : 0 < X := by rw [← hX]; positivity
  have Y0 : 0 < Y := by rw [← hY]; positivity
  have Z0 : 0 < Z := by rw [← hZ]; positivity
  have ZY : Z ≤ Y := by rw [← hY, ← hZ]; linarith
  have YX : Y ≤ X := by rw [← hY, ← hX]; linarith
  have XYZ : X ≤ Y + Z := by rw [← hY, ← hX, ← hZ]; linarith
  have L' : Law X Z Y β := by unfold Law at L ⊢; rw [← hX, ← hY, ← hZ, mul_pow, L]; ring
  have gs' : Y * sin α = Z * sin β := by rw [← hY, ← hZ, mul_assoc, gs]; ring
  have ge' : X = Y * cos α + Z * cos β := by rw [← hX, ← hY, ← hZ, ge]; ring
  have dXY : 2 ^ 40 * (x - y) = X - Y := by rw [← hX, ← hY]; ring
  rw [dXY]
  have sb : 0 ≤ sin β := sin_nonneg_of_nonneg_of_le_pi gβ (by linarith)
  unfold Dat.win
  extract_lets x0 x1 y0 y1 z0 z1 yl d1 cl f d0 a1 a0 w1 w0
  have hyl : (yl : ℝ) ≤ Y := by
    simp only [yl]
    rw [Nat.cast_max, Nat.cast_max]
    refine max_le (max_le ey.1 ?_) ?_
    · rcases le_total x0 z1 with c | c
      · rw [Nat.sub_eq_zero_of_le c]; push_cast; exact Y0.le
      · rw [Nat.cast_sub c]; linarith [ex.1, ez.2]
    · refine (div_le_nat _ _).trans ?_
      push_cast; linarith [ex.1]
  have c1 : ¬ (y1 < z0 ∨ x1 < y0 ∨ y1 < yl) := by
    rintro (h | h | h)
    · have : (y1 : ℝ) < z0 := by exact_mod_cast h
      linarith [ey.2, ez.1]
    · have : (x1 : ℝ) < y0 := by exact_mod_cast h
      linarith [ex.2, ey.1]
    · have : (y1 : ℝ) < yl := by exact_mod_cast h
      linarith [ey.2]
  have hd1 : X - Y ≤ d1 := by
    have a : X - Y ≤ Z * cos β := by
      have := mul_le_mul_of_nonneg_left (cos_le_one α) Y0.le
      linarith
    have cβ : 0 ≤ cos β := cos_nonneg_of_mem_Icc ⟨by linarith, gβ'.le⟩
    have cb := cos_le' H (ht'.trans ht) b0 (by linarith)
    have e : (z1 * (1048577 - D.C[b.t0]!) : ℕ) / (1048576 : ℕ) < (d1 : ℝ) := by
      have := lt_div_nat (z1 * (1048577 - D.C[b.t0]!)) (b := 1048576) (by norm_num)
      simp only [d1]; push_cast at this ⊢; exact this
    have g : Z * (2 ^ 20 * cos β) ≤ z1 * ((1048577 - D.C[b.t0]! : ℕ) : ℝ) := mul_le_mul ez.2 cb (by positivity) (Nat.cast_nonneg _)
    rw [Nat.cast_mul, div_lt_iff₀ (by norm_num)] at e
    push_cast at e g; linarith
  have hd0 : (d0 : ℝ) ≤ X - Y := by
    have cc := cos_ge H ht gβ b1.le
    have x0p : (0 : ℝ) < x0 := by exact_mod_cast hpos
    have q := diff_ge (c := (cl : ℝ) / 2 ^ 20) x0p ex.1 Y0 Z0 ez.1 ez.2 YX L' (by rw [div_le_iff₀ (by norm_num)]; linarith)
    have hf : ∀ v : ℕ, (f v : ℝ) ≤ max 0 ((v : ℝ) * (cl / 2 ^ 20) - (v : ℝ) ^ 2 / (2 * x0)) := fun v => by
      simp only [f]
      rcases le_total (v * cl / 1048576) (v * v / (2 * x0) + 1) with c | c
      · rw [Nat.sub_eq_zero_of_le c]; simp
      · rw [Nat.cast_sub c]
        refine le_max_of_le_right ?_
        have a := div_le_nat (v * cl) 1048576
        have b := lt_div_nat (v * v) (b := 2 * x0) (by omega)
        push_cast at a b ⊢
        have e : (v : ℝ) * (cl / 2 ^ 20) = v * cl / 1048576 := by norm_num; ring
        rw [e, sq]; linarith
    simp only [d0]
    rw [Nat.cast_min]
    refine (min_le_min (hf z0) (hf z1)).trans ?_
    rw [← max_min_distrib_left]
    exact max_le (by linarith) q
  have c2 : ¬ (x1 < y0 + d0 ∨ y1 + d1 < x0) := by
    rintro (h | h)
    · have : (x1 : ℝ) < y0 + d0 := by exact_mod_cast h
      linarith [ex.2, ey.1]
    · have : (y1 : ℝ) + d1 < x0 := by exact_mod_cast h
      linarith [ex.1, ey.2]
  have mβ : β ∈ Set.Icc 0 π := ⟨gβ, by linarith⟩
  have LL : Law ((1 - s) * (x0 : ℝ) + s * x1) ((1 - u) * (z0 : ℝ) + u * z1) Y β := by rw [qx, qz]; exact L'
  have c3 : ¬ ((((b.t0 != 0 && b.t0 != 1024 && D.loT x0 x1 z0 z1 y1 b.t0) || (b.t1 != 0 && D.upT x0 x1 z0 z1 y0 b.t1)) : Bool) = true) := by
    rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
    rintro (⟨⟨-, h'⟩, h⟩ | ⟨-, h⟩)
    · have := loT_lt H.cos hs hu (by rw [qx]; exact X0) (by rw [qz]; exact Z0) mβ LL mI (H.pt_mono hK) Y0.le ey.2 (by omega) (by simpa using h') h
      linarith
    · have := upT_ok H.cos hs hu (by rw [qx]; exact X0) (by rw [qz]; exact Z0) mβ LL ey.1 (by omega) h
      linarith
  rw [if_neg (by simpa only [Bool.or_eq_true, decide_eq_true_eq, or_assoc] using c1), if_neg (by simpa only [Bool.or_eq_true, decide_eq_true_eq] using c2), if_neg c3]
  have m1 := half_mem ht
  have m0 := half_mem (ht'.trans ht)
  have W1 : w1 ≤ 512 ∧ α ≤ (w1 : ℕ) * st := by
    refine wup_ok H.cos (y := Y) (v := Z * sin β) Y0 hyl ?_ gα gs' 12 _ 1 (by omega)
    have a := sH_ok H.cos ht
    have sb' : sin β ≤ sin (b.t1 * st) := sin_le_sin_of_le_of_le_pi_div_two (by linarith) m1.2 b1.le
    have : Z * (2 ^ 20 * sin β) ≤ z1 * (D.sH b.t1 : ℝ) := mul_le_mul ez.2 (by linarith) (by positivity) (Nat.cast_nonneg _)
    simp only [a1]; push_cast; linarith
  have W0 : w0 ≤ 512 ∧ (w0 : ℕ) * st ≤ α := by
    refine wdn_ok H.cos (y := Y) (v := Z * sin β) Y0 ey.2 ?_ gα gs' 12 _ 1 (by omega)
    have a := sL_ok H.cos (ht'.trans ht)
    have sb' : sin (b.t0 * st) ≤ sin β := sin_le_sin_of_le_of_le_pi_div_two (by linarith [m0.1]) gβ'.le b0
    have : z0 * (D.sL b.t0 : ℝ) ≤ Z * (2 ^ 20 * sin β) := mul_le_mul ez.1 (by linarith) (Nat.cast_nonneg _) Z0.le
    simp only [a0]; push_cast; linarith
  split_ifs with d d'
  · exact ⟨_, rfl, W1.1, d, W0.2, W1.2, hd0, hd1⟩
  · refine ⟨_, rfl, by norm_num, by norm_num, by simpa using gα.1, ?_, hd0, hd1⟩
    have := W1.2; rw [d'] at this; push_cast at this ⊢; linarith
  · refine ⟨_, rfl, W1.1, Nat.sub_lt (by omega) (by norm_num), le_trans ?_ W0.2, W1.2, hd0, hd1⟩
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : w1 - 1 ≤ w0)) hst.le
end
end SigmaFifteen.Tri
