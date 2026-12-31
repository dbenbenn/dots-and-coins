import Solutions.Sigma15.NumCol1
/-!
# The integer checker: a bin as an exact union of pieces in columns

The definitions are in `NumColS.lean`, `colGeo_ok` is the result.
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs Rule

/-- a piece with its own uniform coordinates -/
theorem law_self {R : Set PQ} (hR : Region R) {f : PQ → PQ} {φ : PQ → ℝ × ℝ} {S : Set (PQ × ℝ × ℝ)} {b : Box} (h : Law (nu R) S f φ) (hb : b.OKS S) : LawOK R f b :=
  ⟨PQ, inferInstance, nu R, f, φ, S, hR.isProbabilityMeasure, h, hb, rfl⟩

theorem pc_ok {tab ld : ℕ} (ht : TabOK tab) {P : Pc} (h : P.chk tab ld = true) :
    Region (P.R ld) ∧ (P.v0 : ℝ) ≤ 2 ^ 40 * √3 * volume.real (P.R ld) ∧ 2 ^ 40 * √3 * volume.real (P.R ld) ≤ P.v1 ∧ LawOK (P.R ld) id P.b ∧ LawOK (P.R ld) unitPt P.bM := by
  unfold Pc.chk at h
  cases h2 : Nat.beq P.kind 2 with
  | true =>
    rw [h2, cond_true] at h
    have e : P.R ld = binR (P.uc - P.uh) (P.uc + P.uh) P.la P.lb ld := by unfold Pc.R; rw [if_neg (by rw [Nat.eq_of_beq_eq_true h2]; norm_num)]
    rw [e]; exact blob_ok ht h
  | false =>
    rw [h2, cond_false, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨hk, h⟩ := h
    have e : P.R ld = (P.toP ld).R := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with k | k
      · have h' := h
        simp only [Piece.chk, Pc.toP, k, show Nat.beq 0 1 = false from rfl, cond_false, regChk, Bool.and_eq_true, Nat.ble_eq] at h'
        have hu : P.uh ≤ P.uc := h'.1.1.1.1.1.1.1.1.1.2
        simp only [Pc.R, Piece.R, Pc.toP, k, show Nat.beq 0 1 = false from rfl, Reg.R, regN, binR, Nat.cast_sub hu, Nat.cast_add, zero_ne_one, if_false, Bool.false_eq_true]
      · simp only [Pc.R, Piece.R, Pc.toP, k, show Nat.beq 1 1 = true from rfl, if_true]
    obtain ⟨a, b, c, φ, S, SM, l1, o1, l2, o2⟩ := piece_ok ht h
    rw [← e] at a b c l1 l2
    exact ⟨a, b, c, law_self a l1 o1, law_self a l2 o2⟩

theorem pcAll_ok {tab ld : ℕ} {L : List Pc} (h : pcAll tab ld L = true) : ∀ P ∈ L, P.chk tab ld = true := by
  induction L with
  | nil => simp
  | cons Q L ih =>
    simp only [pcAll, Bool.and_eq_true] at h
    intro P hP
    rcases List.mem_cons.1 hP with rfl | hP
    · exact h.1
    · exact ih h.2 P hP
theorem sumP_eq (f : Pc → ℕ) (L : List Pc) : sumP f L = (L.map f).sum := by
  induction L with
  | nil => rfl
  | cons P L ih => simp [sumP, ih]
theorem relOK_ok {et V0 V1 : ℕ} {L : List Pc} (h : relOK et V0 V1 L = true) :
    ∀ P ∈ L, P.v1 * 70368744177664 ≤ (1073741824 + et) * P.w * V0 ∧ (1073741824 - et) * P.w * V1 ≤ P.v0 * 70368744177664 := by
  induction L with
  | nil => simp
  | cons Q L ih =>
    simp only [relOK, Bool.and_eq_true, Nat.ble_eq] at h
    intro P hP
    rcases List.mem_cons.1 hP with rfl | hP
    · exact h.1
    · exact ih h.2 P hP
theorem fin_sumG {α : Type*} (L : List α) (f : α → ℝ) : ∑ j : Fin L.length, f L[j] = (L.map f).sum := by
  rw [← Fin.sum_univ_fun_getElem]; rfl

/-- nothing of the hexagon is above the level `l` before the direction `q` -/
theorem Bin_null {p q l l' : ℝ} (h0 : 0 ≤ p) (hpq : p ≤ q) (h1 : q ≤ Real.pi / 6) (hl : 0 < l) (hh : l ≤ l') (hs : sec2 q ≤ l) (F : PQ → ℝ) : ∫ y in Bin p q l l', F y = 0 := by
  have a := (area_le h0 hpq le_rfl h1 hl hh (.inr hs)).2
  rw [sub_self, mul_zero, zero_div] at a
  have b : volume.real (Bin p q l l') = 0 := le_antisymm (nonpos_of_mul_nonpos_right a (by positivity)) measureReal_nonneg
  exact setIntegral_measure_zero _ ((measureReal_eq_zero_iff (Bin_fin _ _ _ _)).1 b)

theorem binR_eq (p q l l' ld : ℕ) : binR p q l l' ld = Bin (bin_ang p) (bin_ang q) (l / ld) (l' / ld) := rfl

/-- **The pieces fill the columns.** -/
theorem fill_ok {tab a1 la lb ld : ℕ} (ht : TabOK tab) (ha : a1 ≤ 256) (hd : 1 ≤ ld) (hla : ld ≤ la) (hab : la ≤ lb) (hlb : 3 * lb ≤ 4 * ld) {F : PQ → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ y, |F y| ≤ C) :
    ∀ (L : List Pc) (p q l : ℕ), colOK tab a1 la lb ld L p q l = true → p ≤ q → la ≤ l → l ≤ lb → q ≤ a1 ∧
      (L.map fun P => ∫ y in P.R ld, F y).sum = (∫ y in binR p q l lb ld, F y) + ∫ y in binR q a1 la lb ld, F y := by
  have hd' : (0 : ℝ) < ld := by exact_mod_cast hd
  have lev : ∀ {x y : ℕ}, x ≤ y → (x : ℝ) / ld ≤ y / ld := fun h => by have : (_ : ℝ) ≤ _ := Nat.cast_le.2 h; gcongr
  have pos : ∀ {x : ℕ}, la ≤ x → 0 < (x : ℝ) / ld := fun {x} h => by have : (0 : ℝ) < x := Nat.cast_pos.2 (by omega : 0 < x); positivity
  have h43 : (lb : ℝ) / ld ≤ 4 / 3 := by
    rw [div_le_div_iff₀ hd' (by norm_num)]
    have : ((3 * lb : ℕ) : ℝ) ≤ ((4 * ld : ℕ) : ℝ) := by exact_mod_cast hlb
    push_cast at this; linarith
  have self : ∀ q l l' : ℕ, ∫ y in binR q q l l' ld, F y = 0 := fun q l l' => by rw [binR_eq, Bin_self]; simp
  intro L
  induction L with
  | nil =>
    intro p q l h _ _ _
    simp only [colOK, Bool.and_eq_true] at h
    have e1 := Nat.eq_of_beq_eq_true h.1; have e2 := Nat.eq_of_beq_eq_true h.2
    subst e1 e2
    exact ⟨le_rfl, by rw [self, self]; simp⟩
  | cons P L ih =>
    -- one piece at the level `l` of the column `[p, Q)`
    have step : ∀ p Q l : ℕ, P.uc = p + P.uh → P.uc + P.uh = Q → P.la = l → la ≤ l → l ≤ lb →
        cond (Nat.beq P.kind 1) (cond (Nat.beq (3 *' lb) (4 *' ld)) true (below (entry tab (P.uc +' P.uh)) lb ld) && colOK tab a1 la lb ld L (P.uc +' P.uh) (P.uc +' P.uh) la)
          (Nat.ble P.la P.lb && Nat.ble P.lb lb && cond (Nat.beq P.lb lb) (colOK tab a1 la lb ld L (P.uc +' P.uh) (P.uc +' P.uh) la) (colOK tab a1 la lb ld L p (P.uc +' P.uh) P.lb)) = true →
        Q ≤ a1 ∧ (∫ y in P.R ld, F y) + (L.map fun P => ∫ y in P.R ld, F y).sum = (∫ y in binR p Q l lb ld, F y) + ∫ y in binR Q a1 la lb ld, F y := by
      intro p Q l e1 e2 e3 l1 l2 h
      have hpQ : p ≤ Q := by omega
      have eR : P.uc - P.uh = p := by omega
      simp only [add', e2] at h
      cases hk : Nat.beq P.kind 1 with
      | true =>
        rw [hk, cond_true, Bool.and_eq_true] at h
        obtain ⟨i1, i2⟩ := ih Q Q la h.2 le_rfl le_rfl hab
        have hQ := i1.trans ha
        refine ⟨i1, ?_⟩
        have hs : sec2 (bin_ang Q) ≤ (lb : ℝ) / ld := by
          cases hc : Nat.beq (3 *' lb) (4 *' ld) with
          | true =>
            have e : 3 * lb = 4 * ld := Nat.eq_of_beq_eq_true hc
            have e : (3 : ℝ) * lb = 4 * ld := by exact_mod_cast e
            refine (sec2_le (ang_nn Q) (ang_le hQ)).trans (le_of_eq ?_)
            rw [div_eq_div_iff (by norm_num) hd'.ne']; linarith
          | false => rw [hc, cond_false] at h; exact below_ok ht hQ h.1
        have e : P.R ld = Bin (bin_ang p) (bin_ang Q) (l / ld) (4 / 3) := by
          unfold Pc.R edgeR; rw [if_pos (Nat.eq_of_beq_eq_true hk), ang_sub e1, ang_add, e2, e3]
        rw [i2, self, zero_add, e, Bin_lev (ang_nn p) (pos l1) hF hC (ang_le hQ) (lev l2) h43, Bin_null (ang_nn p) (ang_mono hpQ) (ang_le hQ) (pos hab) h43 hs, add_zero, binR_eq, binR_eq]
      | false =>
        rw [hk, cond_false, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq, e3] at h
        obtain ⟨⟨k1, k2⟩, h⟩ := h
        have e : P.R ld = binR p Q l P.lb ld := by
          unfold Pc.R; rw [if_neg (fun hh => by rw [hh] at hk; exact absurd hk (by decide)), eR, e2, e3]
        have cut : Q ≤ a1 → ∫ y in binR p Q l lb ld, F y = (∫ y in binR p Q l P.lb ld, F y) + ∫ y in binR p Q P.lb lb ld, F y := fun hQ => by
          simp only [binR_eq]; exact Bin_lev (ang_nn p) (pos l1) hF hC (ang_le (hQ.trans ha)) (lev k1) (lev k2)
        cases hc : Nat.beq P.lb lb with
        | true =>
          rw [hc, cond_true] at h
          obtain ⟨i1, i2⟩ := ih Q Q la h le_rfl le_rfl hab
          refine ⟨i1, ?_⟩
          rw [i2, self, zero_add, e, Nat.eq_of_beq_eq_true hc]
        | false =>
          rw [hc, cond_false] at h
          obtain ⟨i1, i2⟩ := ih p Q P.lb h hpQ (l1.trans k1) k2
          refine ⟨i1, ?_⟩
          rw [i2, e, cut i1, add_assoc]
    intro p q l h hpq l1 l2
    rw [List.map_cons, List.sum_cons]
    simp only [colOK, Bool.and_eq_true] at h
    obtain ⟨⟨e1, e2⟩, h⟩ := h
    have e1 : P.uc = p + P.uh := Nat.eq_of_beq_eq_true e1
    cases hb : Nat.beq p q with
    | true =>
      rw [hb, cond_true] at e2
      have hb := Nat.eq_of_beq_eq_true hb
      subst hb
      obtain ⟨i1, i2⟩ := step p (P.uc + P.uh) la e1 rfl (Nat.eq_of_beq_eq_true e2) le_rfl hab h
      refine ⟨by omega, ?_⟩
      rw [i2, self, zero_add]
      simp only [binR_eq]
      exact (Bin_dir (ang_nn p) (ang_mono (by omega)) (pos le_rfl) hF hC (ang_mono i1) (ang_le ha)).symm
    | false =>
      rw [hb, cond_false, Bool.and_eq_true] at e2
      exact step p q l e1 (Nat.eq_of_beq_eq_true e2.2) (Nat.eq_of_beq_eq_true e2.1) l1 l2 h

/-- **Weights near the true ones**: `t j` true weight, `w j` weight, `m j` mean. -/
theorem mix_rel {n : ℕ} {t w m : Fin n → ℝ} {E R : ℝ} (hm : ∀ j, m j ∈ Set.Icc (0 : ℝ) 1) (ht : ∑ j, t j = 1) (hw : ∑ j, w j = 1) (hE : ∑ j, max (w j - t j) 0 ≤ E) (hR : ∀ j, |t j - w j| ≤ R * w j) :
    |∑ j, t j * m j - ∑ j, w j * m j| ≤ E ∧ |∑ j, t j * m j - ∑ j, w j * m j| ≤ R * ∑ j, w j * m j ∧ |∑ j, t j * m j - ∑ j, w j * m j| ≤ R * (1 - ∑ j, w j * m j) := by
  have e : ∑ j, t j * m j - ∑ j, w j * m j = ∑ j, (t j - w j) * m j := by rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  have e' : ∑ j, t j * m j - ∑ j, w j * m j = -∑ j, (t j - w j) * (1 - m j) := by
    have : ∑ j, (t j - w j) * (1 - m j) = (∑ j, t j - ∑ j, w j) - (∑ j, t j * m j - ∑ j, w j * m j) := by
      simp only [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, ht, hw]; ring
  have key : ∀ k : Fin n → ℝ, (∀ j, k j ∈ Set.Icc (0 : ℝ) 1) → -∑ j, (t j - w j) * k j ≤ E ∧ |∑ j, (t j - w j) * k j| ≤ R * ∑ j, w j * k j := by
    intro k hk
    constructor
    · rw [← Finset.sum_neg_distrib]
      refine (Finset.sum_le_sum fun j _ => ?_).trans hE
      calc -((t j - w j) * k j) = (w j - t j) * k j := by ring
        _ ≤ max (w j - t j) 0 * k j := by have := (hk j).1; gcongr; exact le_max_left _ _
        _ ≤ _ := mul_le_of_le_one_right (le_max_right _ _) (hk j).2
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul, abs_of_nonneg (hk j).1, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hR j) (hk j).1
  obtain ⟨a1, a2⟩ := key m hm
  obtain ⟨b1, b2⟩ := key (fun j => 1 - m j) fun j => ⟨by linarith [(hm j).2], by linarith [(hm j).1]⟩
  refine ⟨abs_le.2 ⟨by rw [e]; linarith, by rw [e']; exact b1⟩, by rw [e]; exact a2, ?_⟩
  rw [e', abs_neg]
  refine b2.trans (le_of_eq ?_)
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hw]

/-- **The check of a bin as a union of pieces is sound.** -/
theorem colGeo_ok {tab a0 a1 la lb ld : ℕ} {L : List Pc} {ew et V0 V1 : ℕ} (ht : TabOK tab) (h : colGeo tab a0 a1 la lb ld L ew et V0 V1 = true) :
    Region (binR a0 a1 la lb ld) ∧ (V0 : ℝ) ≤ 2 ^ 40 * √3 * volume.real (binR a0 a1 la lb ld) ∧ 2 ^ 40 * √3 * volume.real (binR a0 a1 la lb ld) ≤ V1 ∧
    (∀ y ∈ binR a0 a1 la lb ld, 0 < y.1) ∧ (L.map Pc.w).sum = 2 ^ 16 ∧
    (∀ P ∈ L, IsProbabilityMeasure (nu (P.R ld)) ∧ LawOK (P.R ld) id P.b ∧ LawOK (P.R ld) unitPt P.bM) ∧
    ∀ (F : PQ → ℝ), Measurable F → (∀ y, F y ∈ Set.Icc (0 : ℝ) 1) →
      |∫ y, F y ∂nu (binR a0 a1 la lb ld) - ∑ j : Fin L.length, ((L[j]).w : ℝ) / 2 ^ 16 * ∫ y, F y ∂nu ((L[j]).R ld)| ≤ ew / 2 ^ 30 ∧
      |∫ y, F y ∂nu (binR a0 a1 la lb ld) - ∑ j : Fin L.length, ((L[j]).w : ℝ) / 2 ^ 16 * ∫ y, F y ∂nu ((L[j]).R ld)| ≤
        et / 2 ^ 30 * ∑ j : Fin L.length, ((L[j]).w : ℝ) / 2 ^ 16 * ∫ y, F y ∂nu ((L[j]).R ld) ∧
      |∫ y, F y ∂nu (binR a0 a1 la lb ld) - ∑ j : Fin L.length, ((L[j]).w : ℝ) / 2 ^ 16 * ∫ y, F y ∂nu ((L[j]).R ld)| ≤
        et / 2 ^ 30 * (1 - ∑ j : Fin L.length, ((L[j]).w : ℝ) / 2 ^ 16 * ∫ y, F y ∂nu ((L[j]).R ld)) := by
  simp only [colGeo, Bool.and_eq_true, sumP_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, ⟨⟨d1, d2⟩, hcol⟩⟩, a1'⟩, a2⟩, a3⟩, hw⟩, he⟩, hrel⟩, hall⟩ := h
  simp only [Nat.ble_eq, mul', sub'] at c1 c2 c3 c4 c5 d1 a1' a2 a3 he
  have hw : (L.map Pc.w).sum = 65536 := Nat.eq_of_beq_eq_true hw
  have hP := fun P hP => pc_ok ht (pcAll_ok hall P hP)
  have hrel := relOK_ok hrel
  generalize fstP L = p at *
  have hd : (0 : ℝ) < ld := by exact_mod_cast c2
  have hla : (1 : ℝ) ≤ la / ld := by rw [le_div_iff₀ hd, one_mul]; exact_mod_cast c3
  have hlb : (la : ℝ) / ld ≤ lb / ld := by gcongr
  have hhi : (lb : ℝ) / ld ≤ 4 / 3 := by
    rw [div_le_div_iff₀ hd (by norm_num)]
    have : ((3 * lb : ℕ) : ℝ) ≤ ((4 * ld : ℕ) : ℝ) := by exact_mod_cast c5
    push_cast at this; linarith
  have q0 : (0 : ℝ) < la / ld := by linarith
  set B := binR a0 a1 la lb ld with hB
  have key : ∀ (F : PQ → ℝ), Measurable F → ∀ C : ℝ, (∀ y, |F y| ≤ C) → ∫ y in B, F y = (L.map fun P => ∫ y in P.R ld, F y).sum := by
    intro F hF C hC
    obtain ⟨i1, i2⟩ := fill_ok ht c1 c2 c3 c4 c5 hF hC L p p la hcol le_rfl le_rfl c4
    have z : ∫ y in binR p p la lb ld, F y = 0 := by rw [binR_eq, Bin_self]; simp
    rw [i2, z, zero_add, hB, binR_eq, binR_eq, Bin_dir (ang_nn a0) (ang_mono d1) q0 hF hC (ang_mono i1) (ang_le c1)]
    have : ∫ y in Bin (bin_ang a0) (bin_ang p) (la / ld) (lb / ld), F y = 0 := by
      cases hb : Nat.beq p a0 with
      | true => rw [Nat.eq_of_beq_eq_true hb, Bin_self]; simp
      | false =>
        rw [hb, cond_false] at d2
        exact Bin_null (ang_nn a0) (ang_mono d1) (ang_le (i1.trans c1)) q0 hlb (below_ok ht (i1.trans c1) d2) F
    rw [this, zero_add]
  have vol := key (fun _ => 1) measurable_const 1 (by simp)
  simp only [setIntegral_const, smul_eq_mul, mul_one] at vol
  have s0 : ((L.map Pc.v0).sum : ℝ) ≤ 2 ^ 40 * √3 * (L.map fun P => volume.real (P.R ld)).sum := by
    rw [Nat.cast_list_sum, List.map_map, ← List.sum_map_mul_left]
    exact List.sum_le_sum fun P h => (hP P h).2.1
  have s1 : 2 ^ 40 * √3 * (L.map fun P => volume.real (P.R ld)).sum ≤ ((L.map Pc.v1).sum : ℝ) := by
    rw [Nat.cast_list_sum, List.map_map, ← List.sum_map_mul_left]
    exact List.sum_le_sum fun P h => (hP P h).2.2.1
  rw [← vol] at s0 s1
  have V0le : (V0 : ℝ) ≤ 2 ^ 40 * √3 * volume.real B := le_trans (by exact_mod_cast a2) s0
  have leV1 : 2 ^ 40 * √3 * volume.real B ≤ V1 := s1.trans (by exact_mod_cast a3)
  have V0pos : (1 : ℝ) ≤ V0 := by exact_mod_cast a1'
  have hp : 0 < 2 ^ 40 * √3 := by positivity
  have Bpos : 0 < volume.real B := by
    by_contra hn
    have : 2 ^ 40 * √3 * volume.real B ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp.le (not_lt.1 hn)
    linarith
  have memB := fun y => mem_Bin (y := y) (hi := (lb : ℝ) / ld) (ang_nn a0) (ang_le c1) q0
  have hBin : B = Bin (bin_ang a0) (bin_ang a1) (la / ld) (lb / ld) := rfl
  refine ⟨⟨hBin ▸ measurableSet_Bin _ _ _ _ (ang_nn a0) (ang_le c1), fun y hy => hy.1, fun y hy => hla.trans hy.2.1, fun y hy => hy.2.2.1.trans_le hhi, fun h0 => ?_⟩, V0le, leV1,
    fun y hy => ((memB y).1 hy).2.2.2.1, hw, fun P h => ⟨(hP P h).1.isProbabilityMeasure, (hP P h).2.2.2⟩, fun F hF h01 => ?_⟩
  · rw [measureReal_def, h0] at Bpos; simp at Bpos
  have hC : ∀ y, |F y| ≤ 1 := fun y => by rw [abs_of_nonneg (h01 y).1]; exact (h01 y).2
  have hR : ∀ P ∈ L, 0 < volume.real (P.R ld) := fun P h => by
    have r := (hP P h).1
    exact ENNReal.toReal_pos r.pos (PartA2.ne_top_of_subset r.hex)
  have m01 : ∀ P ∈ L, ∫ y, F y ∂nu (P.R ld) ∈ Set.Icc (0 : ℝ) 1 := fun P h => by
    have r := (hP P h).1
    have hS := PartA2.ne_top_of_subset r.hex
    have b1 : 0 ≤ ∫ y in P.R ld, F y := integral_nonneg fun y => (h01 y).1
    have b2 := setIntegral_mono (μ := volume) (s := P.R ld) (int_on hF hC hS) (integrableOn_const hS (C := (1 : ℝ))) fun y => (h01 y).2
    have v := hR P h
    rw [int_nu, inv_mul_eq_div]
    exact ⟨by positivity, (div_le_one v).2 (by simpa using b2)⟩
  have V1pos : (0 : ℝ) < V1 := by linarith
  have t0 : ∀ P ∈ L, (P.v0 : ℝ) / V1 ≤ volume.real (P.R ld) / volume.real B := fun P h => by
    rw [div_le_div_iff₀ V1pos Bpos]
    have := mul_le_mul (hP P h).2.1 leV1 (by positivity) (by positivity)
    refine le_of_mul_le_mul_left ?_ hp
    linarith
  have t1 : ∀ P ∈ L, volume.real (P.R ld) / volume.real B ≤ (P.v1 : ℝ) / V0 := fun P h => by
    rw [div_le_div_iff₀ Bpos (by linarith)]
    have := mul_le_mul (hP P h).2.2.1 V0le (by positivity) (by positivity)
    refine le_of_mul_le_mul_left ?_ hp
    linarith
  have hm := mix_rel (n := L.length) (t := fun j => volume.real ((L[j]).R ld) / volume.real B) (w := fun j => ((L[j]).w : ℝ) / 2 ^ 16) (m := fun j => ∫ y, F y ∂nu ((L[j]).R ld))
    (E := (ew : ℝ) / 2 ^ 30) (R := (et : ℝ) / 2 ^ 30) (fun j => m01 _ (List.getElem_mem _)) ?_ ?_ ?_ ?_
  · have e : ∫ y, F y ∂nu B = ∑ j : Fin L.length, volume.real ((L[j]).R ld) / volume.real B * ∫ y, F y ∂nu ((L[j]).R ld) := by
      rw [int_nu B, key F hF 1 hC, fin_sumG L fun P => volume.real (P.R ld) / volume.real B * ∫ y, F y ∂nu (P.R ld), ← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun P h => ?_)
      have := hR P h
      rw [int_nu]; field_simp
    rw [e]; exact hm
  · rw [fin_sumG L fun P => volume.real (P.R ld) / volume.real B]
    simp only [div_eq_mul_inv]
    rw [List.sum_map_mul_right, ← vol, mul_inv_cancel₀ Bpos.ne']
  · rw [fin_sumG L fun P => (P.w : ℝ) / 2 ^ 16]
    simp only [div_eq_mul_inv]
    rw [List.sum_map_mul_right, show (L.map fun P => (P.w : ℝ)) = (L.map Pc.w).map Nat.cast by rw [List.map_map]; rfl, ← Nat.cast_list_sum, hw]; norm_num
  · rw [fin_sumG L fun P => max ((P.w : ℝ) / 2 ^ 16 - volume.real (P.R ld) / volume.real B) 0]
    have n1 : (L.map fun P => max ((P.w : ℝ) / 2 ^ 16 - volume.real (P.R ld) / volume.real B) 0).sum ≤ ((L.map fun P => P.w * V1 - 65536 * P.v0).sum : ℝ) / (65536 * V1) := by
      rw [Nat.cast_list_sum, List.map_map, div_eq_mul_inv, ← List.sum_map_mul_right]
      refine List.sum_le_sum fun P h => max_le ?_ (by dsimp only [Function.comp]; positivity)
      have q := t0 P h
      have b := sub_ge (P.w * V1) (65536 * P.v0)
      dsimp only [Function.comp]
      rw [← div_eq_mul_inv]
      refine le_trans ?_ (div_le_div_of_nonneg_right b (by positivity))
      push_cast
      rw [sub_div, mul_div_mul_right _ _ V1pos.ne', mul_div_mul_left _ _ (by norm_num : (65536 : ℝ) ≠ 0)]
      norm_num at q ⊢; linarith
    refine n1.trans ?_
    have he := (Nat.cast_le (α := ℝ)).2 he
    rw [Nat.cast_mul, Nat.cast_mul] at he
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast at he ⊢
    linarith
  · intro j
    have hj : L[j] ∈ L := List.getElem_mem _
    generalize L[j] = P at *
    obtain ⟨r1, r2⟩ := hrel P hj
    have r1 := (Nat.cast_le (α := ℝ)).2 r1
    have r2 := (Nat.cast_le (α := ℝ)).2 r2
    have sb := sub_ge 1073741824 et
    simp only [Nat.cast_mul, Nat.cast_add] at r1 r2
    push_cast at r1 r2 sb
    have k0 := t0 P hj
    have k1 := t1 P hj
    generalize volume.real (P.R ld) / volume.real B = t at *
    have u1 : t ≤ (1 + et / 2 ^ 30) * (P.w / 2 ^ 16) := by
      refine k1.trans ?_
      rw [div_le_iff₀ (by linarith)]
      linarith
    have u0 : (1 - et / 2 ^ 30) * (P.w / 2 ^ 16) ≤ t := by
      refine le_trans ?_ k0
      rw [le_div_iff₀ V1pos]
      have : ((1073741824 : ℝ) - et) * P.w * V1 ≤ ((1073741824 - et : ℕ) : ℝ) * P.w * V1 := by gcongr
      linarith
    rw [abs_le]; constructor <;> linarith
end SigmaFifteen.Num
