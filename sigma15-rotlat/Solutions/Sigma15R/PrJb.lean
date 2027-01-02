import Solutions.Sigma15R.PrJ
/-! # Pairs: soundness of the chord of a piece (`satV`, `lineOf`, `chdV`, `chord`) -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.FarR.Pair
open MeasureTheory TM SigmaFourteen
open SigmaFifteen.FarR.OneB (I64)
open SigmaFifteen.FarR.OneB.I64
open SigmaFifteen.One (b15)
variable {t : Fin 4 → ℝ}

/-! ### Values of the small functions -/
theorem z_clS {n : ℕ} (x : I64 n) : (clS x).z = max 0 (min x.z 67108864) := by
  have e0 : (0 : Int64).toInt = 0 := rfl
  have e1 : (67108864 : Int64).toInt = 67108864 := by decide
  unfold clS z
  split
  · rename_i h; rw [Int64.le_iff_toInt_le, Int64.le_iff_toInt_le, e0, e1] at h; show x.v.toInt = _; omega
  · rename_i h; rw [Int64.le_iff_toInt_le, Int64.le_iff_toInt_le, e0, e1] at h
    split <;> rename_i k <;> rw [Int64.lt_iff_toInt_lt, e0] at k
    · show (0 : Int64).toInt = _; rw [e0]; omega
    · show (67108864 : Int64).toInt = _; rw [e1]; omega
theorem fit_of {x : Int64} (h0 : -1073741824 ≤ x.toInt) (h1 : x.toInt ≤ 1073741824) : fit x = true := by
  have e1 : (-1073741824 : Int64).toInt = -1073741824 := by decide
  have e2 : (1073741824 : Int64).toInt = 1073741824 := by decide
  unfold fit; rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, Int64.le_iff_toInt_le, Int64.le_iff_toInt_le, e1, e2]; exact ⟨h0, h1⟩
theorem z_cl30 {x : Int64} (h0 : -1073741824 ≤ x.toInt) (h1 : x.toInt ≤ 1073741824) : (cl30 x).z = x.toInt := by
  unfold cl30; rw [dif_pos (fit_of h0 h1)]; rfl
theorem z_mxIf (c : Bool) (x y : I64 2304576371818496) : (mxIf c x y).z = if c then max x.z y.z else x.z := by
  unfold mxIf; split
  · exact z_mx x y
  · rfl
theorem z_dn36 (x : I64 2304576371818496) : x.z ≤ 37748736 * (dn36 x).z := by
  have e : (x.v / 37748736).toInt = x.v.toInt.tdiv 37748736 := Int64.toInt_div_of_ne_right _ _ (by decide)
  have k : (x.v / 37748736).toInt.natAbs ≤ 2304576371818496 / 37748736 := by rw [e, Int.natAbs_tdiv]; exact Nat.div_le_div_right x.h
  have q := add_ok (⟨x.v / 37748736, k⟩ : I64 (2304576371818496 / 37748736)) (⟨1, by decide⟩ : I64 1) (by decide)
  have o : (1 : Int64).toInt = 1 := rfl
  simp only at q; rw [o] at q
  have f : fit (x.v / 37748736 + 1) = true := fit_of (by rw [q]; omega) (by rw [q]; omega)
  unfold dn36; simp only []; rw [dif_pos f]
  show x.v.toInt ≤ 37748736 * (x.v / 37748736 + 1).toInt
  rw [q, e]
  have := Int.mul_tdiv_add_tmod x.v.toInt 37748736
  have m := Int.tmod_lt_of_pos x.v.toInt (show (0 : ℤ) < 37748736 by decide)
  omega

/-! ### The line above the clipped sum -/
/-- a clipped number -/
def cl (y : ℝ) : ℝ := max 0 (min y 67108864)
theorem cl_clS {n : ℕ} (x : I64 n) : ((clS x).z : ℝ) = cl x.z := by rw [z_clS]; unfold cl; push_cast; rfl
/-- the weights of a `W3` -/
def wv (w : W3) (l : ℕ) : ℝ := (if l = 0 then (w.a.z : ℝ) else if l = 1 then (w.b.z : ℝ) else w.c.z) / 1048576
/-- `Φ(G) - s G` at `x = 36 · 2^26 G`, units `2^-46 / 36` -/
def fR (A B C s x : ℝ) : ℝ := A * cl (x - 2415919104) + B * cl (x - 2483027968) + C * cl (x - 2550136832) - s * x
theorem z_phS (w : W3) (s : Wt) (G : G36) : ((phS w s G).z : ℝ) = fR w.a.z w.b.z w.c.z s.z G.z := by
  have b0 : B0.z = 2415919104 := by decide
  have b1 : B1.z = 2483027968 := by decide
  have b2 : B2.z = 2550136832 := by decide
  unfold phS fR; simp only [z_sub, z_add, z_mul, Int.cast_add, Int.cast_sub, Int.cast_mul, cl_clS, b0, b1, b2]; norm_num

theorem cl_lo {y : ℝ} (h : y ≤ 0) : cl y = 0 := by unfold cl; rw [min_eq_left (by linarith), max_eq_left h]
theorem cl_mid {y : ℝ} (h : 0 ≤ y) (h1 : y ≤ 67108864) : cl y = y := by unfold cl; rw [min_eq_left h1, max_eq_right h]
theorem cl_hi {y : ℝ} (h : 67108864 ≤ y) : cl y = 67108864 := by unfold cl; rw [min_eq_right h, max_eq_right (by norm_num)]

theorem seg {f : ℝ → ℝ} {l h x M α β : ℝ} (e : ∀ y, l ≤ y → y ≤ h → f y = α * y + β) (h0 : l ≤ x) (h1 : x ≤ h) (hl : f l ≤ M) (hh : f h ≤ M) : f x ≤ M := by
  rw [e _ le_rfl (h0.trans h1)] at hl; rw [e _ (h0.trans h1) le_rfl] at hh; rw [e _ h0 h1]
  rcases le_total 0 α with a | a
  · linarith [mul_le_mul_of_nonneg_left h1 a]
  · linarith [mul_le_mul_of_nonpos_left h0 a]

theorem fR_le {A B C s lo hi x M : ℝ} (h0 : lo ≤ x) (h1 : x ≤ hi) (hl : fR A B C s lo ≤ M) (hh : fR A B C s hi ≤ M)
    (hb : ∀ b, (b = 2415919104 ∨ b = 2483027968 ∨ b = 2550136832 ∨ b = 2617245696) → lo ≤ b → b ≤ hi → fR A B C s b ≤ M) : fR A B C s x ≤ M := by
  have L : ∀ b, (b = 2415919104 ∨ b = 2483027968 ∨ b = 2550136832 ∨ b = 2617245696) → b ≤ x → fR A B C s (max lo b) ≤ M := fun b k kx => by
    rcases le_total lo b with h | h
    · rw [max_eq_right h]; exact hb b k h (kx.trans h1)
    · rw [max_eq_left h]; exact hl
  have H : ∀ b, (b = 2415919104 ∨ b = 2483027968 ∨ b = 2550136832 ∨ b = 2617245696) → x ≤ b → fR A B C s (min hi b) ≤ M := fun b k kx => by
    rcases le_total hi b with h | h
    · rw [min_eq_left h]; exact hh
    · rw [min_eq_right h]; exact hb b k (h0.trans kx) h
  rcases le_total x 2415919104 with a | a
  · refine seg (α := -s) (β := 0) (fun y y0 y1 => ?_) h0 (le_min h1 a) hl (H _ (by norm_num) a)
    have y1 := y1.trans (min_le_right _ _)
    unfold fR; rw [cl_lo (by linarith), cl_lo (by linarith), cl_lo (by linarith)]; ring
  rcases le_total x 2483027968 with b | b
  · refine seg (α := A - s) (β := -A * 2415919104) (fun y y0 y1 => ?_) (max_le h0 a) (le_min h1 b) (L _ (by norm_num) a) (H _ (by norm_num) b)
    have y1 := y1.trans (min_le_right _ _); have y0 := (le_max_right _ _).trans y0
    unfold fR; rw [cl_mid (by linarith) (by linarith), cl_lo (by linarith), cl_lo (by linarith)]; ring
  rcases le_total x 2550136832 with c | c
  · refine seg (α := B - s) (β := A * 67108864 - B * 2483027968) (fun y y0 y1 => ?_) (max_le h0 b) (le_min h1 c) (L _ (by norm_num) b) (H _ (by norm_num) c)
    have y1 := y1.trans (min_le_right _ _); have y0 := (le_max_right _ _).trans y0
    unfold fR; rw [cl_hi (by linarith), cl_mid (by linarith) (by linarith), cl_lo (by linarith)]; ring
  rcases le_total x 2617245696 with d | d
  · refine seg (α := C - s) (β := A * 67108864 + B * 67108864 - C * 2550136832) (fun y y0 y1 => ?_) (max_le h0 c) (le_min h1 d) (L _ (by norm_num) c) (H _ (by norm_num) d)
    have y1 := y1.trans (min_le_right _ _); have y0 := (le_max_right _ _).trans y0
    unfold fR; rw [cl_hi (by linarith), cl_hi (by linarith), cl_mid (by linarith) (by linarith)]; ring
  · refine seg (α := -s) (β := A * 67108864 + B * 67108864 + C * 67108864) (fun y y0 y1 => ?_) (max_le h0 d) h1 (L _ (by norm_num) d) hh
    have y0 := (le_max_right _ _).trans y0
    unfold fR; rw [cl_hi (by linarith), cl_hi (by linarith), cl_hi (by linarith)]; ring

theorem phS_congr (w : W3) (s : Wt) {G G' : G36} (h : G.z = G'.z) : (phS w s G).z = (phS w s G').z := by
  have a := z_phS w s G; have b := z_phS w s G'; rw [h] at a; exact_mod_cast a.trans b.symm

theorem mxIf_l (c : Bool) (x y : I64 2304576371818496) : x.z ≤ (mxIf c x y).z := by
  rw [z_mxIf]; split
  · exact le_max_left _ _
  · exact le_rfl
theorem mxIf_r {c : Bool} (h : c = true) (x y : I64 2304576371818496) : y.z ≤ (mxIf c x y).z := by
  rw [z_mxIf, if_pos h]; exact le_max_right _ _
theorem phM_ge (w : W3) (s : Wt) (lo hi : G36) : (phS w s lo).z ≤ (phM w s lo hi).z ∧ (phS w s hi).z ≤ (phM w s lo hi).z ∧
    ∀ B : G36, (B = B0 ∨ B = B1 ∨ B = B2 ∨ B = B3) → lo.z ≤ B.z → B.z ≤ hi.z → (phS w s B).z ≤ (phM w s lo hi).z := by
  have b0 : B0.z = 2415919104 := by decide
  have b1 : B1.z = 2483027968 := by decide
  have b2 : B2.z = 2550136832 := by decide
  have b3 : B3.z = 2617245696 := by decide
  have m0 : (phS w s lo).z ≤ (mx (phS w s lo) (phS w s hi)).z := by rw [z_mx]; exact le_max_left _ _
  have m1 : (phS w s hi).z ≤ (mx (phS w s lo) (phS w s hi)).z := by rw [z_mx]; exact le_max_right _ _
  have ends : ∀ B : G36, lo.z = B.z ∨ hi.z = B.z → (phS w s B).z ≤ (mx (phS w s lo) (phS w s hi)).z := fun B h => by
    rcases h with h | h
    · rw [← phS_congr w s h]; exact m0
    · rw [← phS_congr w s h]; exact m1
  unfold phM; simp only []
  split
  · rename_i h
    rw [Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff, Int64.le_iff_toInt_le, Int64.le_iff_toInt_le] at h
    change hi.z ≤ B0.z ∨ B3.z ≤ lo.z at h
    refine ⟨m0, m1, fun B hB k0 k1 => ends B ?_⟩
    clear ends m0 m1
    rcases hB with e | e | e | e <;> rw [e] at k0 k1 ⊢ <;> omega
  · clear b0 b1 b2 b3
    generalize mx (phS w s lo) (phS w s hi) = m at *
    have dich : ∀ B : G36, lo.z ≤ B.z → B.z ≤ hi.z → (lt lo B && lt B hi) = true ∨ (phS w s B).z ≤ m.z := fun B k0 k1 => by
      rcases k0.lt_or_eq with a | a
      · rcases k1.lt_or_eq with b | b
        · exact Or.inl (by rw [Bool.and_eq_true, lt_iff, lt_iff]; exact ⟨a, b⟩)
        · exact Or.inr (ends B (Or.inr b.symm))
      · exact Or.inr (ends B (Or.inl a))
    have c3 := mxIf_l (lt lo B3 && lt B3 hi) m (phS w s B3)
    have d3 := fun h => mxIf_r (c := lt lo B3 && lt B3 hi) h m (phS w s B3)
    generalize mxIf (lt lo B3 && lt B3 hi) m (phS w s B3) = n3 at *
    have c2 := mxIf_l (lt lo B2 && lt B2 hi) n3 (phS w s B2)
    have d2 := fun h => mxIf_r (c := lt lo B2 && lt B2 hi) h n3 (phS w s B2)
    generalize mxIf (lt lo B2 && lt B2 hi) n3 (phS w s B2) = n2 at *
    have c1 := mxIf_l (lt lo B1 && lt B1 hi) n2 (phS w s B1)
    have d1 := fun h => mxIf_r (c := lt lo B1 && lt B1 hi) h n2 (phS w s B1)
    generalize mxIf (lt lo B1 && lt B1 hi) n2 (phS w s B1) = n1 at *
    have c0 := mxIf_l (lt lo B0 && lt B0 hi) n1 (phS w s B0)
    have d0 := fun h => mxIf_r (c := lt lo B0 && lt B0 hi) h n1 (phS w s B0)
    generalize mxIf (lt lo B0 && lt B0 hi) n1 (phS w s B0) = n0 at *
    have e1 := c1.trans c0; have e2 := c2.trans e1; have e3 := c3.trans e2
    refine ⟨m0.trans e3, m1.trans e3, fun B hB k0 k1 => ?_⟩
    rcases dich B k0 k1 with h | h
    · rcases hB with e | e | e | e <;> rw [e] at h ⊢
      · exact d0 h
      · exact (d1 h).trans c0
      · exact (d2 h).trans e1
      · exact (d3 h).trans e2
    · exact h.trans e3

theorem Phi_eq (w : W3) (G : ℝ) (s : ℝ) : Phi (wv w) G = (fR w.a.z w.b.z w.c.z s (2415919104 * G) + s * (2415919104 * G)) / 2533274790395904 := by
  have k : ∀ l : ℕ, max 0 (min (b15 (l + 1)) G - b15 l) = cl (2415919104 * G - (2415919104 + 67108864 * l)) / 2415919104 := fun l => by
    unfold cl b15
    rw [eq_div_iff (by norm_num), max_mul_of_nonneg _ _ (by norm_num), sub_mul, min_mul_of_nonneg _ _ (by norm_num), zero_mul, ← min_sub_sub_right, min_comm]
    congr 2
    · ring
    · push_cast; ring
  unfold Phi fR
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, k, k, k]
  unfold wv; norm_num; ring

/-- the line with the given slope -/
theorem line_ok (w : W3) (s : Wt) {lo hi : G36} {G : ℝ} (h0 : (lo.z : ℝ) ≤ 2415919104 * G) (h1 : 2415919104 * G ≤ hi.z) :
    Phi (wv w) G ≤ s.z / 1048576 * G + (dn36 (phM w s lo hi)).z / 67108864 := by
  obtain ⟨a, b, c⟩ := phM_ge w s lo hi
  have d := z_dn36 (phM w s lo hi)
  have b0 : (B0.z : ℝ) = 2415919104 := by have : B0.z = 2415919104 := by decide
                                          rw [this]; norm_num
  have b1 : (B1.z : ℝ) = 2483027968 := by have : B1.z = 2483027968 := by decide
                                          rw [this]; norm_num
  have b2 : (B2.z : ℝ) = 2550136832 := by have : B2.z = 2550136832 := by decide
                                          rw [this]; norm_num
  have b3 : (B3.z : ℝ) = 2617245696 := by have : B3.z = 2617245696 := by decide
                                          rw [this]; norm_num
  have tr : ∀ G : G36, (phS w s G).z ≤ (phM w s lo hi).z → fR w.a.z w.b.z w.c.z s.z G.z ≤ (phM w s lo hi).z := fun G h => by rw [← z_phS]; exact_mod_cast h
  have key : fR w.a.z w.b.z w.c.z s.z (2415919104 * G) ≤ (phM w s lo hi).z := by
    refine fR_le h0 h1 (tr _ a) (tr _ b) ?_
    have tb : ∀ B : G36, (B = B0 ∨ B = B1 ∨ B = B2 ∨ B = B3) → (lo.z : ℝ) ≤ B.z → (B.z : ℝ) ≤ hi.z → fR w.a.z w.b.z w.c.z s.z B.z ≤ (phM w s lo hi).z :=
      fun B hB k0 k1 => tr B (c B hB (by exact_mod_cast k0) (by exact_mod_cast k1))
    rintro b (rfl | rfl | rfl | rfl)
    · have := tb B0 (by simp); rwa [b0] at this
    · have := tb B1 (by simp); rwa [b1] at this
    · have := tb B2 (by simp); rwa [b2] at this
    · have := tb B3 (by simp); rwa [b3] at this
  have d' : ((phM w s lo hi).z : ℝ) ≤ 37748736 * (dn36 (phM w s lo hi)).z := by exact_mod_cast d
  rw [Phi_eq w G s.z, div_le_iff₀ (by norm_num)]
  clear * - key d'
  linarith

theorem lineOf_form (w : W3) (pos : Bool) (lo hi : G36) (at_ : Float) : ∃ s, lineOf w pos lo hi at_ = ⟨s, dn36 (phM w s lo hi)⟩ := by
  unfold lineOf
  extract_lets fix mk s1 l1 z
  split
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
theorem lineOf_spec (w : W3) (pos : Bool) {lo hi : G36} (at_ : Float) {G : ℝ} (h0 : (lo.z : ℝ) ≤ 2415919104 * G) (h1 : 2415919104 * G ≤ hi.z) :
    Phi (wv w) G ≤ (lineOf w pos lo hi at_).s.z / 1048576 * G + (lineOf w pos lo hi at_).k.z / 67108864 := by
  obtain ⟨s, e⟩ := lineOf_form w pos lo hi at_
  rw [e]; exact line_ok w s h0 h1

/-! ### `w` and `K / w` -/
theorem w3_eq (u : Pos) : (w3 u).z = 13510798882111488 + u.z * u.z := by
  unfold w3; rw [z_add, z_mul]; congr 1
theorem wF_spec (u : Pos) : (67108864 : ℝ) ≤ (wF u).z ∧ ((wF u).z : ℝ) ≤ 67108864 * ww (uR u) ∧ 67108864 * ww (uR u) < (wF u).z + 1 := by
  have e := w3_eq u
  have ub : u.z * u.z ≤ 4503599627370496 := by
    have h := z_le u; unfold SS at h
    have h1 : -67108864 ≤ u.z := by omega
    have h2 : u.z ≤ 67108864 := by omega
    nlinarith
  have u0 : 0 ≤ u.z * u.z := mul_self_nonneg _
  have o : (⟨201326592, by decide⟩ : I64 201326592).z = 201326592 := by decide
  have q := z_dv (w3 u) (⟨201326592, by decide⟩ : I64 201326592) (by decide)
  rw [o, Int.tdiv_eq_ediv_of_nonneg (by rw [e]; omega)] at q
  have zW : (wF u).z = (w3 u).z / 201326592 := by
    rw [← q]; unfold wF; simp only []
    split
    · rfl
    · rename_i h; exfalso; apply h
      rw [Int64.le_iff_toInt_le, Int64.le_iff_toInt_le]
      have e1 : (134217728 : Int64).toInt = 134217728 := by decide
      have e2 : (0 : Int64).toInt = 0 := rfl
      rw [e1, e2]
      change 0 ≤ (dv (w3 u) (⟨201326592, by decide⟩ : I64 201326592) (by decide)).z ∧ (dv (w3 u) (⟨201326592, by decide⟩ : I64 201326592) (by decide)).z ≤ _
      rw [q]; omega
  have r : ((w3 u).z : ℝ) = 13510798882111488 * ww (uR u) := by rw [e]; unfold ww uR; push_cast; ring
  have a : 67108864 ≤ (wF u).z ∧ 201326592 * (wF u).z ≤ (w3 u).z ∧ (w3 u).z < 201326592 * (wF u).z + 201326592 := by rw [zW]; omega
  have a0 : (67108864 : ℝ) ≤ (wF u).z := by exact_mod_cast a.1
  have a1 : 201326592 * ((wF u).z : ℝ) ≤ (w3 u).z := by exact_mod_cast a.2.1
  have a2 : ((w3 u).z : ℝ) < 201326592 * (wF u).z + 201326592 := by exact_mod_cast a.2.2
  exact ⟨a0, by linarith, by linarith⟩

theorem cl_ge_min {y : ℝ} : min y 67108864 ≤ cl y := le_max_right _ _
theorem one_z : ((⟨1, by decide⟩ : I64 1).z : ℝ) = 1 := by
  have : (⟨1, by decide⟩ : I64 1).z = 1 := by decide
  rw [this]; norm_num
theorem kw_spec (K : I64 4294967296) (W : I64 134217728) {w : ℝ} (h0 : (67108864 : ℝ) ≤ W.z) (h1 : (W.z : ℝ) ≤ 67108864 * w) (h2 : 67108864 * w < W.z + 1) :
    (K.z : ℝ) * (1 / w) ≤ (kw K W).z := by
  have w1 : 1 ≤ w := by linarith
  have w0 : 0 < w := by linarith
  have o := one_z
  have oZ : (⟨4503599627370496, by decide⟩ : I64 4503599627370496).z = 4503599627370496 := by decide
  have oS : ((⟨4503599627370496, by decide⟩ : I64 4503599627370496).z : ℝ) = 4503599627370496 := by rw [oZ]; norm_num
  have i1 : 1 / w ≤ 1 := by rw [div_le_one w0]; exact w1
  have i0 : 0 < 1 / w := by positivity
  have iw : 67108864 * (1 / w) * w = 67108864 := by field_simp
  have Wi : 67108864 ≤ W.z := by exact_mod_cast h0
  have fin : ∀ {c : I64 SS}, (K.z : ℝ) * (67108864 * (1 / w)) ≤ K.z * c.z → (K.z : ℝ) * (1 / w) ≤ ((shr 26 (K.mul c)).z : ℝ) + 1 := fun {c} h => by
    have f := (fl 26 (K.mul c) (by decide)).2
    rw [z_mul, Int.cast_mul] at f
    norm_num at f h ⊢; linarith
  unfold kw
  split
  · rename_i h
    have k0 : (0 : ℝ) ≤ K.z := by exact_mod_cast (show (0 : ℤ) ≤ K.z from Int64.le_iff_toInt_le.1 h.1)
    rw [z_wk, z_add _ (⟨1, by decide⟩ : I64 1), Int.cast_add, o]
    refine fin (mul_le_mul_of_nonneg_left ?_ k0)
    rw [cl_clS, z_add _ (⟨1, by decide⟩ : I64 1), Int.cast_add, o]
    refine le_trans (le_min ?_ (by linarith)) cl_ge_min
    have d := dv_up (⟨4503599627370496, by decide⟩ : I64 4503599627370496) W h.2
    rw [oS] at d
    generalize ((dv (⟨4503599627370496, by decide⟩ : I64 4503599627370496) W h.2).z : ℝ) = D at *
    have D0 : 0 < D + 1 := by by_contra k; nlinarith
    have := mul_le_mul_of_nonneg_right h1 D0.le
    refine le_of_mul_le_mul_right ?_ w0
    rw [iw]; linarith
  · rename_i h
    have hk : K.z < 0 := by
      by_contra k; apply h
      exact ⟨Int64.le_iff_toInt_le.2 (show (0 : ℤ) ≤ K.z by omega), Int64.le_iff_toInt_le.2 (show (1 : ℤ) ≤ W.z by omega)⟩
    have zW : (W.add (⟨1, by decide⟩ : I64 1)).z = W.z + 1 := by rw [z_add]; rfl
    have hW : (1 : Int64) ≤ (W.add (⟨1, by decide⟩ : I64 1)).v := Int64.le_iff_toInt_le.2 (show (1 : ℤ) ≤ (W.add (⟨1, by decide⟩ : I64 1)).z by rw [zW]; omega)
    simp only []; rw [dif_pos hW]
    have k0 : (K.z : ℝ) ≤ 0 := by exact_mod_cast hk.le
    rw [z_wk, z_add _ (⟨1, by decide⟩ : I64 1), Int.cast_add, o]
    refine fin (mul_le_mul_of_nonpos_left ?_ k0)
    rw [cl_clS]
    have q := z_dv (⟨4503599627370496, by decide⟩ : I64 4503599627370496) (W.add (⟨1, by decide⟩ : I64 1)) hW
    rw [zW, oZ, Int.tdiv_eq_ediv_of_nonneg (by norm_num)] at q
    have q1 := Int.mul_ediv_self_le (x := 4503599627370496) (k := W.z + 1) (by omega)
    rw [← q] at q1
    have q2 : ((W.z : ℝ) + 1) * (dv (⟨4503599627370496, by decide⟩ : I64 4503599627370496) (W.add (⟨1, by decide⟩ : I64 1)) hW).z ≤ 4503599627370496 := by exact_mod_cast q1
    have q3 : (0 : ℝ) ≤ (dv (⟨4503599627370496, by decide⟩ : I64 4503599627370496) (W.add (⟨1, by decide⟩ : I64 1)) hW).z := by
      rw [q]; exact_mod_cast Int.ediv_nonneg (by norm_num) (by omega)
    generalize ((dv (⟨4503599627370496, by decide⟩ : I64 4503599627370496) (W.add (⟨1, by decide⟩ : I64 1)) hW).z : ℝ) = D at *
    unfold cl
    refine max_le (by positivity) ((min_le_left _ _).trans ?_)
    have := mul_le_mul_of_nonneg_right h2.le q3
    refine le_of_mul_le_mul_right ?_ w0
    rw [iw]; linarith

/-! ### The ranges -/
theorem z36 {n : ℕ} (x : I64 n) (h) : ((x.mul (⟨36, by decide⟩ : I64 36) h).z : ℝ) = x.z * 36 := by
  have : (⟨36, by decide⟩ : I64 36).z = 36 := by decide
  rw [z_mul, this]; push_cast; rfl
theorem gLo_spec (ht : Cube t) {a b : TM} {f g : ℝ} (ha : Mem a t f) (hb : Mem b t g) (oa : a.ok = true) (ob : b.ok = true) (f0 : 0 ≤ f) (g0 : 0 ≤ g) {W : I64 134217728} {w : ℝ}
    (hw : (W.z : ℝ) ≤ 67108864 * w) : ∃ m : ℝ, 0 ≤ m ∧ m ≤ f ∧ m ≤ g ∧ ((gLo a b W).z : ℝ) ≤ 2415919104 * (min m 1 * w) := by
  have la := ha.lo_le ht oa; have lb := hb.lo_le ht ob
  have e : ((gLo a b W).z : ℝ) = (shr 26 ((clS (mn a.lo b.lo)).mul W)).z * 36 := z36 _ (by decide)
  have h := (fl 26 ((clS (mn a.lo b.lo)).mul W) (by decide)).1
  rw [z_mul, Int.cast_mul, cl_clS, z_mn, Int.cast_min] at h
  rw [e]
  generalize ((shr 26 ((clS (mn a.lo b.lo)).mul W)).z : ℝ) = G at *
  norm_num at la lb
  set c := cl (min (a.lo.z : ℝ) b.lo.z) with hc
  have c0 : 0 ≤ c := le_max_left _ _
  have c1 : c ≤ 67108864 := max_le (by norm_num) (min_le_right _ _)
  have cf : c ≤ 67108864 * f := max_le (by positivity) ((min_le_left _ _).trans ((min_le_left _ _).trans la))
  have cg : c ≤ 67108864 * g := max_le (by positivity) ((min_le_left _ _).trans ((min_le_right _ _).trans lb))
  refine ⟨c / 67108864, by positivity, by linarith, by linarith, ?_⟩
  rw [min_eq_left (by linarith)]
  clear_value c
  have := mul_le_mul_of_nonneg_left hw c0
  norm_num at h; linarith
theorem gHi_spec (ht : Cube t) {a b : TM} {f g : ℝ} (ha : Mem a t f) (hb : Mem b t g) (oa : a.ok = true) (ob : b.ok = true) {W : I64 134217728} {w : ℝ} (w0 : 0 ≤ w)
    (hw : 67108864 * w < W.z + 1) : 2415919104 * (min (max f g) 1 * w) ≤ ((gHi a b W).z : ℝ) := by
  have la := ha.le_hi ht oa; have lb := hb.le_hi ht ob
  have o := one_z
  have e : ((gHi a b W).z : ℝ) = ((shr 26 ((clS (mx a.hi b.hi)).mul (W.add (⟨1, by decide⟩ : I64 1)))).add (⟨1, by decide⟩ : I64 1)).z * 36 := z36 _ (by decide)
  have h := (fl 26 ((clS (mx a.hi b.hi)).mul (W.add (⟨1, by decide⟩ : I64 1))) (by decide)).2
  rw [z_mul, Int.cast_mul, cl_clS, z_mx, Int.cast_max, z_add _ (⟨1, by decide⟩ : I64 1), Int.cast_add, o] at h
  rw [e, z_add _ (⟨1, by decide⟩ : I64 1), Int.cast_add, o]
  generalize ((shr 26 ((clS (mx a.hi b.hi)).mul (W.add (⟨1, by decide⟩ : I64 1)))).z : ℝ) = G at *
  norm_num at la lb
  set c := cl (max (a.hi.z : ℝ) b.hi.z) with hc
  have c0 : 0 ≤ c := le_max_left _ _
  have k : 67108864 * min (max f g) 1 ≤ c := by
    refine le_trans (le_min ?_ ?_) cl_ge_min
    · rcases le_total f g with h | h
      · rw [max_eq_right h]; linarith [min_le_left g 1, le_max_right (a.hi.z : ℝ) b.hi.z]
      · rw [max_eq_left h]; linarith [min_le_left f 1, le_max_left (a.hi.z : ℝ) b.hi.z]
    · linarith [min_le_right (max f g) 1]
  clear_value c
  have m1 := mul_le_mul_of_nonneg_right k w0
  have m2 := mul_le_mul_of_nonneg_left hw.le c0
  norm_num at h ⊢; linarith

theorem satV_spec (ht : Cube t) {d : Act} {N a b : ℝ} (hd : ActM d t N a b) {u : Pos} (h : (satV d u).ok = true) :
    Mem (satV d u) t (SQ N a b (uR u)) ∧ 0 < a + uR u * b := by
  have hD : Mem (d.a.add (TM.mulk 26 d.b (u.wk 2147483648))) t (a + uR u * b) := by
    have := hd.ha.add (hd.hb.mulk ht 26 (u.wk 2147483648) (by decide))
    rw [z_wk] at this
    unfold uR; rw [mul_comm (_ / _) b]; exact this
  refine ⟨(hd.hN.div ht hD).sqr ht, ?_⟩
  unfold satV at h
  generalize d.a.add (TM.mulk 26 d.b (u.wk 2147483648)) = D at *
  have h1 : (TM.div d.N D).ok = true := (L31_z (mk6_ok h).1).1
  unfold TM.div at h1; simp only [] at h1
  split at h1
  · rename_i hm
    have o := (mk6_ok h1).1
    simp only [Bool.and_eq_true] at o
    have l := hD.lo_le ht (L31_z o.1.1.2).1
    have := toR hm.1
    linarith
  · cases h1

/-! ### The chord -/
theorem z_div12 {n : ℕ} (x : I64 n) (hn : n ≤ 4294967300) (_ : 0 ≤ x.z) : x.z ≤ 12 * (cl30 (x.v / 12 + 1)).z := by
  have e : (x.v / 12).toInt = x.v.toInt.tdiv 12 := Int64.toInt_div_of_ne_right _ _ (by decide)
  have k : (x.v / 12).toInt.natAbs ≤ n / 12 := by rw [e, Int.natAbs_tdiv]; exact Nat.div_le_div_right x.h
  have q := add_ok (⟨x.v / 12, k⟩ : I64 (n / 12)) (⟨1, by decide⟩ : I64 1) (by omega)
  have o : (1 : Int64).toInt = 1 := rfl
  simp only at q; rw [o] at q
  rw [z_cl30 (by rw [q]; omega) (by rw [q]; omega), q, e]
  show x.v.toInt ≤ _
  have := Int.mul_tdiv_add_tmod x.v.toInt 12
  have m := Int.tmod_lt_of_pos x.v.toInt (show (0 : ℤ) < 12 by decide)
  omega
/-- the correction for the curvature of `1 / w` -/
def cvf (K : I64 4294967296) (h : I64 SS) : I64 BB :=
  if 0 < K.v then cl30 ((((shr 26 ((shr 26 (K.mul h)).add (⟨1, by decide⟩ : I64 1) |>.mul h)).add (⟨1, by decide⟩ : I64 1)).v) / 12 + 1) else ⟨0, by decide⟩
theorem cvf_spec (K : I64 4294967296) (h : I64 SS) (h0 : 0 ≤ h.z) : max ((K.z : ℝ) / 67108864) 0 * (((h.z : ℝ) / 67108864) ^ 2 / 12) ≤ (cvf K h).z / 67108864 := by
  unfold cvf
  split
  · rename_i k
    have k0 : 0 < K.z := Int64.lt_iff_toInt_lt.1 k
    have o := one_z
    have a1 := (fl 26 (K.mul h) (by decide)).2
    have b1 := (fl 26 (((shr 26 (K.mul h)).add (⟨1, by decide⟩ : I64 1)).mul h) (by decide)).2
    have oz : (⟨1, by decide⟩ : I64 1).z = 1 := by decide
    have a2 : 0 ≤ (shr 26 (K.mul h)).z := by rw [z_shr, z_mul]; exact Int.ediv_nonneg (mul_nonneg k0.le h0) (by norm_num)
    have b2 : 0 ≤ (shr 26 (((shr 26 (K.mul h)).add (⟨1, by decide⟩ : I64 1)).mul h)).z := by
      rw [z_shr, z_mul, z_add _ (⟨1, by decide⟩ : I64 1), oz]; exact Int.ediv_nonneg (mul_nonneg (by omega) h0) (by norm_num)
    have d := z_div12 ((shr 26 (((shr 26 (K.mul h)).add (⟨1, by decide⟩ : I64 1)).mul h)).add (⟨1, by decide⟩ : I64 1)) (by decide) (by rw [z_add _ (⟨1, by decide⟩ : I64 1), oz]; omega)
    have d : (((shr 26 (((shr 26 (K.mul h)).add (⟨1, by decide⟩ : I64 1)).mul h)).add (⟨1, by decide⟩ : I64 1)).z : ℝ) ≤ 12 * ((cl30 (((shr 26 (((shr 26 (K.mul h)).add (⟨1, by decide⟩ : I64 1)).mul h)).add (⟨1, by decide⟩ : I64 1)).v / 12 + 1)).z : ℝ) := by exact_mod_cast d
    generalize ((cl30 (((shr 26 (((shr 26 (K.mul h)).add (⟨1, by decide⟩ : I64 1)).mul h)).add (⟨1, by decide⟩ : I64 1)).v / 12 + 1)).z : ℝ) = C at *
    rw [z_add _ (⟨1, by decide⟩ : I64 1), Int.cast_add, o] at d
    generalize ((shr 26 (((shr 26 (K.mul h)).add (⟨1, by decide⟩ : I64 1)).mul h)).z : ℝ) = B at *
    rw [z_mul, Int.cast_mul, z_add _ (⟨1, by decide⟩ : I64 1), Int.cast_add, o] at b1
    rw [z_mul, Int.cast_mul] at a1
    generalize ((shr 26 (K.mul h)).z : ℝ) = A at *
    have h0' : (0 : ℝ) ≤ h.z := by exact_mod_cast h0
    have k0' : (0 : ℝ) < K.z := by exact_mod_cast k0
    rw [max_eq_left (by positivity)]
    clear * - a1 b1 d h0'
    have m := mul_le_mul_of_nonneg_right a1.le h0'
    norm_num at a1 b1 m
    have e : (K.z : ℝ) / 67108864 * ((h.z / 67108864) ^ 2 / 12) = (K.z * h.z * h.z) / 3626777458843887524118528 := by ring
    rw [e, div_le_div_iff₀ (by norm_num) (by norm_num)]
    linarith
  · rename_i k
    have k0 : K.z ≤ 0 := by
      by_contra a; exact k (Int64.lt_iff_toInt_lt.2 (show (0 : ℤ) < K.z by omega))
    have : (K.z : ℝ) ≤ 0 := by exact_mod_cast k0
    rw [max_eq_right (by linarith)]
    have z0 : (⟨0, by decide⟩ : I64 BB).z = 0 := by decide
    rw [z0]; norm_num

/-- one term of a partner added to the end value of the chord -/
def tt (l : Ln) (s r : TM) : TM := if l.s.v == 0 then r else r.add (TM.mulk 20 s (l.s.wk 2147483648))
theorem tt_mem (ht : Cube t) {l : Ln} {s r : TM} {ρ σ : ℝ} (hr : Mem r t ρ) (hs : l.s.z = 0 ∨ Mem s t σ) : Mem (tt l s r) t (ρ + l.s.z / 1048576 * σ) := by
  unfold tt
  split
  · rename_i h
    have : l.s.z = 0 := by rw [beq_iff_eq] at h; unfold z; rw [h]; rfl
    rw [this]; simpa using hr
  · rename_i h
    have hs := hs.resolve_left fun k => h (by rw [beq_iff_eq]; exact Int64.toInt_inj.1 k)
    have := hr.add (hs.mulk ht 20 (l.s.wk 2147483648) (by decide))
    rw [z_wk] at this
    norm_num at this; rwa [mul_comm (_ / _) σ]

/-- the constant part of an end value -/
theorem end_spec {K : I64 4294967296} {u : Pos} {h : I64 SS} (h0 : 0 ≤ h.z) (s : Wt) (hc : ((cl30 (((s.mul (⟨64, by decide⟩ : I64 64)).add (kw K (wF u))).add (cvf K h)).v).v == (((s.mul (⟨64, by decide⟩ : I64 64)).add (kw K (wF u))).add (cvf K h)).v) = true) :
    (s.z : ℝ) / 1048576 + K.z / 67108864 * (1 / ww (uR u)) + max ((K.z : ℝ) / 67108864) 0 * (((h.z : ℝ) / 67108864) ^ 2 / 12) ≤ (cl30 (((s.mul (⟨64, by decide⟩ : I64 64)).add (kw K (wF u))).add (cvf K h)).v).z / 67108864 := by
  have c := cvf_spec K h h0
  obtain ⟨a, b, d⟩ := wF_spec u
  have k := kw_spec K (wF u) a b d
  have e : (cl30 (((s.mul (⟨64, by decide⟩ : I64 64)).add (kw K (wF u))).add (cvf K h)).v).z = (((s.mul (⟨64, by decide⟩ : I64 64)).add (kw K (wF u))).add (cvf K h)).z := by
    rw [beq_iff_eq] at hc; unfold z; rw [hc]
  have o : (⟨64, by decide⟩ : I64 64).z = 64 := by decide
  rw [e, z_add, z_add, z_mul, o]; push_cast
  generalize ((cvf K h).z : ℝ) = C at *; generalize ((kw K (wF u)).z : ℝ) = D at *
  generalize max ((K.z : ℝ) / 67108864) 0 * (((h.z : ℝ) / 67108864) ^ 2 / 12) = E at *
  generalize 1 / ww (uR u) = F at *
  clear * - c k
  linarith

theorem chdV_spec (ht : Cube t) {p q : Pos} (hp : 0 ≤ uR p) (hpq : p.v < q.v) {lw lx ly : Ln} {x0 x1 y0 y1 : TM} (hc : (chdV p q (wF p) (wF q) lw lx ly x0 x1 y0 y1).ok = true) :
    0 ≤ lx.s.z ∧ 0 ≤ ly.s.z ∧ ∀ {X0 X1 Y0 Y1 : ℝ}, (lx.s.z = 0 ∨ Mem x0 t X0 ∧ Mem x1 t X1) → (ly.s.z = 0 ∨ Mem y0 t Y0 ∧ Mem y1 t Y1) →
      ∃ ℓ0 ℓ1 : ℝ, Mem (chdV p q (wF p) (wF q) lw lx ly x0 x1 y0 y1).L0 t ℓ0 ∧ Mem (chdV p q (wF p) (wF q) lw lx ly x0 x1 y0 y1).L1 t ℓ1 ∧ ∀ u ∈ Set.Icc (uR p) (uR q),
        (lw.s.z : ℝ) / 1048576 + (lw.k.z / 67108864 + lx.k.z / 67108864 + ly.k.z / 67108864) * (1 / ww u) + chd (uR p) (uR q) (lx.s.z / 1048576 * X0 + ly.s.z / 1048576 * Y0) (lx.s.z / 1048576 * X1 + ly.s.z / 1048576 * Y1) u
          ≤ chd (uR p) (uR q) ℓ0 ℓ1 u := by
  have lt := uR_lt hpq
  have q1 := uR_le_one q
  have hz : (clS (q.sub p)).z = q.z - p.z := by
    have a : p.z < q.z := Int64.lt_iff_toInt_lt.1 hpq
    have b : 0 ≤ p.z := by
      by_contra k
      have : (p.z : ℝ) < 0 := by exact_mod_cast not_le.1 k
      unfold uR at hp; linarith [div_neg_of_neg_of_pos this (by norm_num : (0 : ℝ) < 2 ^ 26)]
    have c := z_le q; unfold SS at c
    rw [z_clS, z_sub]; omega
  have h0 : 0 ≤ (clS (q.sub p)).z := by rw [z_clS]; omega
  have hr : ((clS (q.sub p)).z : ℝ) / 67108864 = uR q - uR p := by rw [hz]; unfold uR; push_cast; ring
  unfold chdV at hc ⊢; simp only [Bool.and_eq_true, decide_eq_true_iff] at hc ⊢
  obtain ⟨⟨⟨c0, c1⟩, s0⟩, s1⟩ := hc
  refine ⟨Int64.le_iff_toInt_le.1 s0, Int64.le_iff_toInt_le.1 s1, fun {X0 X1 Y0 Y1} hx hy => ?_⟩
  have e0 := end_spec h0 lw.s c0
  have e1 := end_spec h0 lw.s c1
  have Kz : ((((lw.k.add lx.k).add ly.k).wk 4294967296).z : ℝ) / 67108864 = lw.k.z / 67108864 + lx.k.z / 67108864 + ly.k.z / 67108864 := by
    rw [z_wk, z_add, z_add]; push_cast; ring
  rw [Kz, hr] at e0 e1
  refine ⟨_, _, tt_mem ht (tt_mem ht (mem_cst _) (hx.imp id And.left)) (hy.imp id And.left), tt_mem ht (tt_mem ht (mem_cst _) (hx.imp id And.right)) (hy.imp id And.right), fun u hu => ?_⟩
  refine lines_chd hp lt q1 hu ?_ ?_
  · norm_num at e0 ⊢; rw [add_assoc (_ / _ : ℝ) (_ * X0)]; exact add_le_add_left e0 _
  · norm_num at e1 ⊢; rw [add_assoc (_ / _ : ℝ) (_ * X1)]; exact add_le_add_left e1 _

abbrev zl : Ln := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
theorem Phi_congr {v w : ℕ → ℝ} (h : ∀ l < 3, v l = w l) (G : ℝ) : Phi v G = Phi w G := by
  unfold Phi; exact Finset.sum_congr rfl fun l hl => by rw [h l (Finset.mem_range.1 hl)]
/-- the term of one partner, whether its disc is used or not -/
theorem part (ht : Cube t) {X : PQ} {N a b : ℕ → ℝ} (hX : Pd X N a b) {p q : Pos} (hp : 0 ≤ uR p) (hpq : p.v < q.v) {use : Bool} {x0 x1 : TM}
    (hx : use = true → ∃ j < 13, Mem x0 t (SQ (N j) (a j) (b j) (uR p)) ∧ Mem x1 t (SQ (N j) (a j) (b j) (uR q)) ∧ 0 < a j + uR p * b j ∧ 0 < a j + uR q * b j)
    (ok : use = true → x0.ok = true ∧ x1.ok = true) (w : W3) {v : ℕ → ℝ} (hv : ∀ l < 3, v l = wv w l) {l : Ln} (h0 : 0 ≤ l.s.z)
    (hl : (use = true ∧ ∃ at_, l = lineOf w true (gLo x0 x1 (wF p)) (gHi x0 x1 (wF q)) at_) ∨ (use = false ∧ l = zl)) :
    ∃ X0 X1 : ℝ, (l.s.z = 0 ∨ Mem x0 t X0 ∧ Mem x1 t X1) ∧
      TB X v (uR p) (uR q) fun u => (if use = true then 0 else Phi v (ww u) / ww u) + (l.s.z / 1048576 * chd (uR p) (uR q) X0 X1 u + l.k.z / 67108864 * (1 / ww u)) := by
  rcases hl with ⟨rfl, at_, hl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨j, hj, m0, m1, a0, a1⟩ := hx rfl
    obtain ⟨o0, o1⟩ := ok rfl
    refine ⟨_, _, Or.inr ⟨m0, m1⟩, ?_⟩
    obtain ⟨m, mn, k0, k1, g⟩ := gLo_spec ht m0 m1 o0 o1 (sq_nonneg _) (sq_nonneg _) (wF_spec p).2.1
    have g' := gHi_spec ht m0 m1 o0 o1 (ww_pos (uR q)).le (wF_spec q).2.2
    simp only [if_true, zero_add]
    refine TB_line hX hj hp (uR_lt hpq) a0 a1 le_rfl le_rfl k0 k1 mn le_rfl le_rfl (div_nonneg (by exact_mod_cast h0) (by norm_num)) fun G G0 G1 => ?_
    rw [Phi_congr hv, hl]
    exact lineOf_spec w true at_ (g.trans (mul_le_mul_of_nonneg_left G0 (by norm_num))) ((mul_le_mul_of_nonneg_left G1 (by norm_num)).trans g')
  · have z0 : (⟨0, by decide⟩ : I64 262144).z = 0 := by decide
    have z1 : (⟨0, by decide⟩ : I64 1073741824).z = 0 := by decide
    refine ⟨0, 0, Or.inl z0, ?_⟩
    have := TB_full X v (uR p) (uR q)
    simp only [z0, z1]; simpa using this

/-- the weights of the terms in `w` -/
def WW (sw ux uy : Bool) : W3 := if ux then (if uy then wKi else if sw then wKB else wKA) else if uy then (if sw then wKA else wKB) else wKAB
theorem chord_form (p q : Pos) (ux : Bool) (x0 x1 : TM) (uy : Bool) (y0 y1 : TM) : ∃ (sw vx vy : Bool) (lw lx ly : Ln),
    chord p q ux x0 x1 uy y0 y1 = ⟨(chdV p q (wF p) (wF q) lw lx ly x0 x1 y0 y1).ok && (!vx || (x0.ok && x1.ok)) && (!vy || (y0.ok && y1.ok)), (chdV p q (wF p) (wF q) lw lx ly x0 x1 y0 y1).L0, (chdV p q (wF p) (wF q) lw lx ly x0 x1 y0 y1).L1⟩ ∧
    (vx = true → ux = true) ∧ (vy = true → uy = true) ∧ (∃ at_, lw = lineOf (WW sw vx vy) false (gW0 (wF p)) (gW1 (wF q)) at_) ∧
    ((vx = true ∧ ∃ at_, lx = lineOf (if sw then wAi else wBi) true (gLo x0 x1 (wF p)) (gHi x0 x1 (wF q)) at_) ∨ (vx = false ∧ lx = zl)) ∧
    ((vy = true ∧ ∃ at_, ly = lineOf (if sw then wBi else wAi) true (gLo y0 y1 (wF p)) (gHi y0 y1 (wF q)) at_) ∨ (vy = false ∧ ly = zl)) := by
  have sel : ∀ (u c : Bool) (g : Ln), (u && c) = true → (if (u && c) = true then (if u = true then g else zl) else zl) = g := fun u c g h => by
    rw [if_pos h, if_pos (Bool.and_eq_true _ _ ▸ h).1]
  unfold chord
  refine ⟨_, _, _, _, _, _, rfl, ?_, ?_, ⟨_, rfl⟩, ?_, ?_⟩
  · intro h; exact (Bool.and_eq_true _ _ ▸ h).1
  · intro h; exact (Bool.and_eq_true _ _ ▸ h).1
  · rcases Bool.eq_false_or_eq_true (_ : Bool) with h | h
    · exact Or.inl ⟨h, _, sel _ _ _ h⟩
    · exact Or.inr ⟨h, if_neg (by rw [h]; exact Bool.false_ne_true)⟩
  · rcases Bool.eq_false_or_eq_true (_ : Bool) with h | h
    · exact Or.inl ⟨h, _, sel _ _ _ h⟩
    · exact Or.inr ⟨h, if_neg (by rw [h]; exact Bool.false_ne_true)⟩

theorem w_vals (l : ℕ) (hl : l < 3) : wA l = wv wAi l ∧ wB l = wv wBi l ∧ -k0 l = wv wKi l ∧ -k0 l + wA l = wv wKA l ∧ -k0 l + wB l = wv wKB l ∧ -k0 l + wA l + wB l = wv wKAB l := by
  obtain ⟨a0, a1, a2, b0, b1, b2, c0, c1, c2⟩ := k_vals
  have z : wAi.a.z = 68251 ∧ wAi.b.z = 65861 ∧ wAi.c.z = 52531 ∧ wBi.a.z = 81693 ∧ wBi.b.z = 84926 ∧ wBi.c.z = 100668 ∧ wKi.a.z = -149772 ∧ wKi.b.z = -149054 ∧ wKi.c.z = -129379 ∧
    wKA.a.z = -81521 ∧ wKA.b.z = -83193 ∧ wKA.c.z = -76848 ∧ wKB.a.z = -68079 ∧ wKB.b.z = -64128 ∧ wKB.c.z = -28711 ∧ wKAB.a.z = 172 ∧ wKAB.b.z = 1733 ∧ wKAB.c.z = 23820 := by decide
  obtain ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17⟩ := z
  unfold wA wB wv
  interval_cases l
  · simp only [if_true, z0, z3, z6, z9, z12, z15, a0, a1, a2]; norm_num
  · simp only [one_ne_zero, if_false, if_true, z1, z4, z7, z10, z13, z16, b0, b1, b2]; norm_num
  · simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, if_false, z2, z5, z8, z11, z14, z17, c0, c1, c2]; norm_num

/-- the terms in `w` only -/
theorem WW_spec {sw vx vy : Bool} {v v' : ℕ → ℝ} (hv : v = if sw then wA else wB) (hv' : v' = if sw then wB else wA) (G : ℝ) :
    Phi (fun l => -k0 l) G + (if vx = true then 0 else Phi v G) + (if vy = true then 0 else Phi v' G) = Phi (wv (WW sw vx vy)) G := by
  have A := fun l hl => (w_vals l hl).2.2.1
  have B := fun l hl => (w_vals l hl).2.2.2.1
  have C := fun l hl => (w_vals l hl).2.2.2.2.1
  have D := fun l hl => (w_vals l hl).2.2.2.2.2
  have B' := (Phi_add (fun l => -k0 l) wA G).symm.trans (Phi_congr B G)
  have C' := (Phi_add (fun l => -k0 l) wB G).symm.trans (Phi_congr C G)
  have A' := Phi_congr A G
  have D' := (Phi_add (fun l => -k0 l + wA l) wB G).symm.trans (Phi_congr D G)
  rw [Phi_add (fun l => -k0 l) wA G] at D'
  subst hv hv'
  cases sw <;> cases vx <;> cases vy <;> simp only [WW, if_true, if_false, Bool.false_eq_true, add_zero] <;> linarith

/-- **the chord of a piece** -/
theorem chord_spec (ht : Cube t) {X Y : PQ} {NX aX bX NY aY bY : ℕ → ℝ} (hX : Pd X NX aX bX) (hY : Pd Y NY aY bY) {p q : Pos} (hp : 0 ≤ uR p) (hpq : p.v < q.v)
    {ux uy : Bool} {x0 x1 y0 y1 : TM}
    (hx : ux = true → ∃ j < 13, Mem x0 t (SQ (NX j) (aX j) (bX j) (uR p)) ∧ Mem x1 t (SQ (NX j) (aX j) (bX j) (uR q)) ∧ 0 < aX j + uR p * bX j ∧ 0 < aX j + uR q * bX j)
    (hy : uy = true → ∃ j < 13, Mem y0 t (SQ (NY j) (aY j) (bY j) (uR p)) ∧ Mem y1 t (SQ (NY j) (aY j) (bY j) (uR q)) ∧ 0 < aY j + uR p * bY j ∧ 0 < aY j + uR q * bY j)
    (hc : (chord p q ux x0 x1 uy y0 y1).ok = true) :
    ∃ ℓ0 ℓ1 : ℝ, Mem (chord p q ux x0 x1 uy y0 y1).L0 t ℓ0 ∧ Mem (chord p q ux x0 x1 uy y0 y1).L1 t ℓ1 ∧ ∀ u ∈ Set.Icc (uR p) (uR q),
      (Jd X Y u ≤ 0 ∨ Jd X Y u ≤ chd (uR p) (uR q) ℓ0 ℓ1 u / 2) ∧
      ((∀ j < 13, 0 ≤ FF (NX j) (aX j) (bX j) u) → (∀ j < 13, 0 ≤ FF (NY j) (aY j) (bY j) u) → Jd X Y u ≤ chd (uR p) (uR q) ℓ0 ℓ1 u / 2) := by
  have lt := uR_lt hpq
  obtain ⟨sw, vx, vy, lw, lx, ly, e, ux', uy', ⟨at_, hw⟩, fx, fy⟩ := chord_form p q ux x0 x1 uy y0 y1
  rw [e] at hc ⊢; simp only [Bool.and_eq_true] at hc ⊢
  obtain ⟨⟨hc, kx⟩, ky⟩ := hc
  obtain ⟨sx, sy, H⟩ := chdV_spec ht hp hpq hc
  obtain ⟨X0, X1, mx, TX⟩ := part ht hX hp hpq (fun h => hx (ux' h)) (fun h => by rw [h] at kx; simpa using kx) (if sw then wAi else wBi) (v := if sw then wA else wB)
    (fun l hl => by cases sw; exacts [(w_vals l hl).2.1, (w_vals l hl).1]) sx fx
  obtain ⟨Y0, Y1, my, TY⟩ := part ht hY hp hpq (fun h => hy (uy' h)) (fun h => by rw [h] at ky; simpa using ky) (if sw then wBi else wAi) (v := if sw then wB else wA)
    (fun l hl => by cases sw; exacts [(w_vals l hl).1, (w_vals l hl).2.1]) sy fy
  obtain ⟨ℓ0, ℓ1, M0, M1, B⟩ := H mx my
  refine ⟨ℓ0, ℓ1, M0, M1, fun u hu => ?_⟩
  have J := Jd_or hX hY (by cases sw; exacts [Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩]) TX TY hu
  have key : Phi (fun l => -k0 l) (ww u) / ww u + ((if vx = true then 0 else Phi (if sw then wA else wB) (ww u) / ww u) + (lx.s.z / 1048576 * chd (uR p) (uR q) X0 X1 u + lx.k.z / 67108864 * (1 / ww u))) +
      ((if vy = true then 0 else Phi (if sw then wB else wA) (ww u) / ww u) + (ly.s.z / 1048576 * chd (uR p) (uR q) Y0 Y1 u + ly.k.z / 67108864 * (1 / ww u))) ≤ chd (uR p) (uR q) ℓ0 ℓ1 u := by
    refine le_trans ?_ (B u hu)
    have pu := ww_pos u
    have W := WW_spec (sw := sw) (vx := vx) (vy := vy) rfl rfl (ww u)
    have wp : ww (uR p) ≤ ww u := by unfold ww; nlinarith [hu.1]
    have wq : ww u ≤ ww (uR q) := by unfold ww; nlinarith [hu.1, hu.2]
    have L := lineOf_spec (WW sw vx vy) false (lo := gW0 (wF p)) (hi := gW1 (wF q)) at_ (G := ww u)
      (by have e : ((gW0 (wF p)).z : ℝ) = (wF p).z * 36 := z36 _ (by decide)
          rw [e]; linarith [(wF_spec p).2.1])
      (by have e : ((gW1 (wF q)).z : ℝ) = ((wF q).add (⟨1, by decide⟩ : I64 1)).z * 36 := z36 _ (by decide)
          rw [e, z_add _ (⟨1, by decide⟩ : I64 1), Int.cast_add, one_z]; linarith [(wF_spec q).2.2])
    rw [← hw, ← W] at L
    have L := (div_le_div_iff_of_pos_right pu).2 L
    have f1 : ∀ (c : Bool) (y : ℝ), (if c = true then 0 else y / ww u) = (if c = true then 0 else y) * (1 / ww u) := fun c y => by split <;> ring
    rw [f1, f1]
    have f2 : (lw.s.z / 1048576 * ww u + lw.k.z / 67108864) / ww u = (lw.s.z : ℝ) / 1048576 + lw.k.z / 67108864 * (1 / ww u) := by field_simp
    rw [f2, div_eq_mul_one_div] at L
    rw [div_eq_mul_one_div (Phi (fun l => -k0 l) (ww u))]
    have f3 : chd (uR p) (uR q) (lx.s.z / 1048576 * X0 + ly.s.z / 1048576 * Y0) (lx.s.z / 1048576 * X1 + ly.s.z / 1048576 * Y1) u = lx.s.z / 1048576 * chd (uR p) (uR q) X0 X1 u + ly.s.z / 1048576 * chd (uR p) (uR q) Y0 Y1 u := by
      unfold chd; ring
    rw [f3]
    clear * - L
    linarith
  exact ⟨J.1.imp id fun h => h.trans (by linarith), fun h h' => (J.2 h h').trans (by linarith)⟩
end SigmaFifteen.FarR.Pair
