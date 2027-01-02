import Solutions.Sigma14.PartB25
/-! Part B26: soundness of the checks of the pairs of nodes. -/
namespace SigmaFourteen.PartB
open Finset

theorem absd_lan {W m : ℕ} {M : ℤ} (h : (lan W m : ℤ) = M + 2 ^ 24) : (absd (lan W m) 16777216 : ℤ) = |M| := by
  change (((lan W m - 16777216) + (16777216 - lan W m) : ℕ) : ℤ) = _
  rcases Nat.le_total (lan W m) 16777216 with g | g
  · rw [Nat.sub_eq_zero_of_le g, zero_add, Nat.cast_sub g, abs_of_nonpos (by omega)]; push_cast; omega
  · rw [Nat.sub_eq_zero_of_le g, add_zero, Nat.cast_sub g, abs_of_nonneg (by omega)]; push_cast; omega

theorem wsum_eq {W w : ℕ} {M : ℕ → ℤ} (h : ∀ m < 33, (lan W m : ℤ) = M m + 2 ^ 24) : (wsum W w : ℤ) = ∑ m ∈ range 33, |M m| * lan w m := by
  unfold wsum
  rw [sumB_eq]; push_cast
  exact sum_congr rfl fun m hm => by rw [← absd_lan (h m (mem_range.1 hm))]; exact Nat.cast_mul _ _

theorem m4480_eq : m4480 = 2 ^ 4480 - 1 := by change 1 <<< 4480 - 1 = _; rw [shl, one_mul]

theorem dig34 (n : ℕ) : dig n (128 * 34) = n % XX ^ 35 / XX ^ 34 := by
  rw [dig_eq, pow_succ XX 34, Nat.mod_mul_right_div_self]

theorem dig_mod (W TV : ℕ) : dig (W * Nat.land TV m4480) (128 * 34) = dig (W * TV) (128 * 34) := by
  rw [m4480_eq, land_mask, show (2:ℕ) ^ 4480 = XX ^ 35 from pow_mul 2 128 35, dig34, dig34, Nat.mul_mod_mod]

/-- the digit at the first table row -/
theorem dig0 {W TV : ℕ} {M : ℕ → ℤ} {t : ℕ → ℕ → ℤ} (hW : WOK W M) (hT : TOK TV t) : (dig (W * Nat.land TV m4480) 4352 : ℤ) = K0 + ip M (t 0) := by
  obtain ⟨q, h1, h2⟩ := hW
  have h := dig_pk hT q (f := 0) (by norm_num) (by rw [lane_sum h1]; norm_num)
  rw [← h2, lin_tl h1] at h
  exact (congrArg Nat.cast (dig_mod W TV)).trans h

/-- a grid value -/
theorem grid_le {TV cb sg : ℕ} {t : ℕ → ℕ → ℤ} (hT : TRow TV t cb sg) (M : ℕ → ℤ) :
    2 ^ 23 * ply M ((cb:ℝ) / 2 ^ 30 - 1) ≤ ip M (t 0) + 4 * ∑ m ∈ range 33, |(M m : ℝ)| := by
  unfold ply ip
  rw [mul_sum, mul_sum]; push_cast; rw [← sum_add_distrib]
  refine sum_le_sum fun m hm => ?_
  have h := hT.acc 0 (by norm_num) m (mem_range.1 hm)
  rw [abs_sub_comm] at h
  have := (le_abs_self _).trans (abs_mul_le (le_refl |(M m:ℝ)|) h)
  linarith

theorem ply_deriv (M : ℕ → ℤ) (k : ℕ) (x : ℝ) : HasDerivAt (fun x => ∑ m ∈ range 33, (M m : ℝ) * DT m k x) (∑ m ∈ range 33, (M m : ℝ) * DT m (k + 1) x) x :=
  HasDerivAt.fun_sum fun m _ => (DT_hasDeriv m k x).const_mul _

/-- one cell of the grid -/
theorem cell_le {PD p t : ℕ} {TG : TabF} (h : cellok PD (cbF TG t) (cbF TG (t + 1)) p = true) (h31 : cbF TG t ≤ 2 ^ 31) (M : ℕ → ℤ) {V u : ℝ}
    (h0 : ply M (cg TG t) ≤ V) (h1 : ply M (cg TG (t + 1)) ≤ V) (u0 : cg TG (t + 1) ≤ u) (u1 : u ≤ cg TG t) :
    ply M u ≤ V + (∑ m ∈ range 33, |(M m : ℝ)| * ((lan PD m : ℝ) - 4)) / 2 ^ 23 := by
  obtain ⟨hc, H⟩ := cellok_sound h h31
  rcases hc.eq_or_lt with e | hc
  · have : u = cg TG t := by linarith
    rw [this]
    refine h0.trans (le_add_of_nonneg_right (div_nonneg (sum_nonneg fun m hm => mul_nonneg (abs_nonneg _) ?_) (by norm_num)))
    have := (H m (mem_range.1 hm)).1
    have : (4:ℝ) ≤ lan PD m := by exact_mod_cast this
    linarith
  have hd : 0 < (cg TG t - cg TG (t + 1)) ^ 2 := by have := sub_pos.2 hc; positivity
  have := chord_le (ply M) (fun x => ∑ m ∈ range 33, (M m : ℝ) * DT m 1 x) (fun x => ∑ m ∈ range 33, (M m : ℝ) * DT m 2 x) (ply_deriv M 0) (ply_deriv M 1)
    (a := cg TG (t + 1)) (b := cg TG t) (K := (∑ m ∈ range 33, |(M m : ℝ)| * ((lan PD m : ℝ) - 4)) / 2 ^ 23 * 8 / (cg TG t - cg TG (t + 1)) ^ 2) (fun x hx => by
      rw [le_div_iff₀ hd]
      refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) hd.le).trans ?_
      rw [sum_mul, sum_div, sum_mul]
      refine sum_le_sum fun m hm => ?_
      have := (H m (mem_range.1 hm)).2 x hx.1 hx.2
      rw [abs_mul]
      have := mul_le_mul_of_nonneg_left this (abs_nonneg (M m : ℝ))
      linarith) u0 u1
  refine this.trans (add_le_add (max_le h1 h0) (le_of_eq ?_))
  field_simp

/-- the checked grid -/
structure Grid (TG : TabF) (PD ga : ℕ) : Prop where
  row : ∀ t ≤ 512, ∃ p, trow (TG t) p = true
  cell : ∀ t < 512, ∃ p, cellok PD (cbF TG t) (cbF TG (t + 1)) p = true
  seg : segok TG ga = true

variable {TG : TabF} {PD ga : ℕ}

theorem Grid.cb31 (G : Grid TG PD ga) {t : ℕ} (ht : t ≤ 512) : cbF TG t ≤ 2 ^ 31 := by
  obtain ⟨p, h⟩ := G.row t ht; exact (trow_sound h).cb_le

/-- a stretch of the grid: the values at the grid points give a bound between them -/
theorem stretch (G : Grid TG PD ga) (M : ℕ → ℤ) {V : ℝ} {a : ℕ} : ∀ b, a ≤ b → b ≤ 512 → (∀ t, a ≤ t → t ≤ b → ply M (cg TG t) ≤ V) →
    ∀ u : ℝ, cg TG b ≤ u → u ≤ cg TG a → ply M u ≤ V + (∑ m ∈ range 33, |(M m : ℝ)| * ((lan PD m : ℝ) - 4)) / 2 ^ 23 := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base =>
    intro hb hV u h0 h1
    have : u = cg TG a := le_antisymm h1 h0
    rw [this]
    obtain ⟨p, hp⟩ := G.cell 0 (by norm_num)
    have hw := (cellok_sound hp (G.cb31 (by norm_num))).2
    refine (hV a le_rfl le_rfl).trans (le_add_of_nonneg_right (div_nonneg (sum_nonneg fun m hm => mul_nonneg (abs_nonneg _) ?_) (by norm_num)))
    have : (4:ℝ) ≤ lan PD m := by exact_mod_cast (hw m (mem_range.1 hm)).1
    linarith
  | succ b hb ih =>
    intro hb' hV u h0 h1
    rcases le_total (cg TG b) u with g | g
    · exact ih (by omega) (fun t h h' => hV t h (by omega)) u g h1
    · obtain ⟨p, hp⟩ := G.cell b (by omega)
      exact cell_le hp (G.cb31 (by omega)) M (hV b hb (by omega)) (hV (b + 1) (by omega) le_rfl) h0 g

theorem capseg_get {W thr : ℕ} : ∀ (l : List ℕ) (g e : ℕ), lchk TG l g e = true → capseg W thr l = true → ∀ t, g ≤ t → t ≤ e → dig (W * Nat.land (TG t) m4480) 4352 ≤ thr
  | [], g, e, h, _, t, h1, h2 => by
    have : g = e + 1 := Nat.eq_of_beq_eq_true h
    omega
  | a :: l, g, e, h, hc, t, h1, h2 => by
    obtain ⟨ha, hl⟩ := and'_iff.1 h
    obtain ⟨hb, hd⟩ := and'_iff.1 hc
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · have : a = Nat.land (TG g) m4480 := Nat.eq_of_beq_eq_true ha
      rw [← this]; exact Nat.le_of_ble_eq_true hb
    · exact capseg_get l (g + 1) e hl hd t h1 h2

theorem capsegs_get {W R pad : ℕ} : ∀ (l : List (List ℕ)) (q0 : ℕ), lchks TG ga l q0 = true → capsegs W R pad l (q0 + 1) = true → ∀ q, q0 ≤ q → q < 20 →
    ∃ l', lchk TG l' (lan ga q) (lan ga (q + 32)) = true ∧ capseg W (8388608 * dg80 R (80 * (q + 1)) + 1284483674333344243384320 - pad) l' = true
  | [], q0, h, _, q, h1, h2 => by
    have : q0 = 20 := Nat.eq_of_beq_eq_true h
    omega
  | a :: l, q0, h, hc, q, h1, h2 => by
    obtain ⟨ha, hl⟩ := and'_iff.1 h
    obtain ⟨hb, hd⟩ := and'_iff.1 hc
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact ⟨a, ha, hb⟩
    · exact capsegs_get l (q0 + 1) hl hd q h1 h2

/-- `cap q + 1` of the grid -/
theorem seg_le (G : Grid TG PD ga) {W R : ℕ} {M : ℕ → ℤ} {sg : List (List ℕ)} (hl : lchks TG ga sg 0 = true) (hW : WOK W M) (hM : ∀ m < 33, (lan W m : ℤ) = M m + 2 ^ 24)
    (hpad : wsum W PD ≤ 2 ^ 70) (hc : capsegs W R (wsum W PD) sg 1 = true) {q : ℕ} (hq : q < 20) (h12 : lan ga q ≤ lan ga (q + 32)) (h512 : lan ga (q + 32) ≤ 512)
    {u : ℝ} (u0 : cg TG (lan ga (q + 32)) ≤ u) (u1 : u ≤ cg TG (lan ga q)) : ply M u ≤ (dg80 R (80 * (q + 1)) : ℝ) - 2 ^ 30 := by
  obtain ⟨l', h1, h2⟩ := capsegs_get sg 0 hl hc q (Nat.zero_le _) hq
  have eS : ((wsum W PD : ℕ) : ℝ) = ∑ m ∈ range 33, |(M m : ℝ)| * lan PD m := by
    have := wsum_eq (w := PD) hM
    have : ((wsum W PD : ℤ) : ℝ) = ((∑ m ∈ range 33, |M m| * lan PD m : ℤ) : ℝ) := by rw [this]
    push_cast at this; exact this
  have := stretch G M (V := (dg80 R (80 * (q + 1)) : ℝ) - 2 ^ 30 - (∑ m ∈ range 33, |(M m : ℝ)| * ((lan PD m : ℝ) - 4)) / 2 ^ 23) (lan ga (q + 32)) h12 h512 (fun t t0 t1 => by
    obtain ⟨p, hp⟩ := G.row t (by omega)
    obtain ⟨t', T⟩ : ∃ t', TRow (TG t) t' (cbF TG t) (TG t >>> 18048) := ⟨_, trow_sound hp⟩
    have d := capseg_get l' _ _ h1 h2 t t0 t1
    have d0 := dig0 hW T.tok
    have g := grid_le T M
    change 2 ^ 23 * ply M (cg TG t) ≤ _ at g
    rw [Nat.le_sub_iff_add_le (by omega)] at d
    have d : (dig (W * Nat.land (TG t) m4480) 4352 : ℤ) + wsum W PD ≤ 8388608 * dg80 R (80 * (q + 1)) + 1284483674333344243384320 := by exact_mod_cast d
    rw [d0, K0_eq] at d
    have d : ((tT * cM + bM * cT + ip M (t' 0) + wsum W PD : ℤ) : ℝ) ≤ ((8388608 * dg80 R (80 * (q + 1)) + 1284483674333344243384320 : ℤ) : ℝ) := by exact_mod_cast d
    push_cast at d
    rw [eS] at d
    have e4 : ∑ m ∈ range 33, |(M m : ℝ)| * ((lan PD m : ℝ) - 4) = ∑ m ∈ range 33, |(M m : ℝ)| * lan PD m - 4 * ∑ m ∈ range 33, |(M m : ℝ)| := by
      rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun m _ => by ring
    rw [e4]
    norm_num at d
    linarith) u u0 u1
  linarith
end SigmaFourteen.PartB
