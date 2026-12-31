import Solutions.Sigma15.NumEdge
import Solutions.Sigma15.NumBin2
/-!
# The integer checker: a bin as a mixture of pieces

The definitions and the shape of a mixture are in `NumBinS.lean`; `binGeo_ok` is what `NumCell.lean` uses.
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs Rule

def Piece.R (P : Piece) : Set PQ := if P.edge then edgeR P.uc P.uh P.la P.ld else (regN P.uc P.uh P.la P.lb P.ld).R
/-- the bin -/
def binR (a0 a1 la lb ld : ℕ) : Set PQ := Bin (2 * Real.pi * a0 / NA) (2 * Real.pi * a1 / NA) (la / ld) (lb / ld)

theorem piece_ok {tab : ℕ} (ht : TabOK tab) {P : Piece} (h : P.chk tab = true) :
    Region P.R ∧ (P.v0 : ℝ) ≤ 2 ^ 40 * √3 * volume.real P.R ∧ 2 ^ 40 * √3 * volume.real P.R ≤ P.v1 ∧
    ∃ φ S SM, Law (nu P.R) S id φ ∧ P.b.OKS S ∧ Law (nu P.R) SM unitPt φ ∧ P.bM.OKS SM := by
  unfold Piece.chk at h
  unfold Piece.R
  cases he : P.edge with
  | true =>
    rw [he, cond_true] at h
    simp only [if_true]
    exact edge_ok ht h
  | false =>
    rw [he, cond_false] at h
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    simp only [Bool.false_eq_true, if_false]
    obtain ⟨a, b, c⟩ := full_ok ht h1 h2 h3
    simp only [regChk, Bool.and_eq_true, Nat.ble_eq, add', mul'] at h1
    obtain ⟨⟨⟨⟨⟨⟨g1, -⟩, -⟩, g4⟩, g5⟩, g6⟩, -⟩ := h1
    have hd : (0 : ℝ) < P.ld := by exact_mod_cast (by omega : 0 < P.ld)
    have hlb : (P.la : ℝ) ≤ P.lb := by exact_mod_cast (by omega : P.la ≤ P.lb)
    have st := abs_le.1 step_near
    have e : 2 ^ 40 * √3 * volume.real (regN P.uc P.uh P.la P.lb P.ld).R = ((P.lb : ℝ) - P.la) * P.uh * (2 ^ 40 * (2 * Real.pi / NA)) / P.ld := by
      rw [mul_assoc, b]; ring
    have hS : (1 : ℕ) ≤ STEP := by norm_num [STEP]
    simp only [mul', sub', add'] at h4 h5
    have h4' : (P.v0 : ℝ) * P.ld ≤ (P.lb - P.la) * P.uh * (STEP - 1) := by
      have := (Nat.cast_le (α := ℝ)).2 h4
      rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub hS, Nat.cast_one] at this
    have h5' : ((P.lb : ℝ) - P.la) * P.uh * (STEP + 1) ≤ P.v1 * P.ld := by
      have := (Nat.cast_le (α := ℝ)).2 h5
      rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at this
    have h0 : 0 ≤ ((P.lb : ℝ) - P.la) * P.uh := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    refine ⟨a, ?_, ?_, c⟩
    · rw [e, le_div_iff₀ hd]; exact h4'.trans (mul_le_mul_of_nonneg_left (by linarith) h0)
    · rw [e, div_le_iff₀ hd]; exact (mul_le_mul_of_nonneg_left (by linarith) h0).trans h5'

theorem chkAll_ok {tab : ℕ} {L : List Piece} (h : chkAll tab L = true) : ∀ P ∈ L, P.chk tab = true := by
  induction L with
  | nil => simp
  | cons Q L ih =>
    simp only [chkAll, Bool.and_eq_true] at h
    intro P hP
    rcases List.mem_cons.1 hP with rfl | hP
    · exact h.1
    · exact ih h.2 P hP
theorem sumG_eq (f : Piece → ℕ) (L : List Piece) : sumG f L = (L.map f).sum := by
  induction L with
  | nil => rfl
  | cons P L ih => simp [sumG, ih]

theorem ang_sub {uc uh p : ℕ} (h : uc = p + uh) : 2 * Real.pi * ((uc : ℝ) - uh) / NA = bin_ang p := by subst h; unfold bin_ang; push_cast; ring
theorem ang_add (uc uh : ℕ) : 2 * Real.pi * ((uc : ℝ) + uh) / NA = bin_ang (uc + uh) := by unfold bin_ang; push_cast; ring

/-- **The pieces are adjacent**: together they are the part up to the edge before `t`, and the part of the bin after `t`. -/
theorem adj_ok {a1 la lb ld t : ℕ} (ha : a1 ≤ 256) (hta : t ≤ a1) (h1 : 0 < (la : ℝ) / ld) {F : PQ → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ y, |F y| ≤ C) :
    ∀ (L : List Piece) (p : ℕ), adjOK a1 la lb ld t L p = true → p ≤ a1 ∧ (L.map fun P => ∫ y in P.R, F y).sum =
      (∫ y in Bin (bin_ang p) (bin_ang (max p t)) (la / ld) (4 / 3), F y) + ∫ y in Bin (bin_ang (max p t)) (bin_ang a1) (la / ld) (lb / ld), F y := by
  intro L
  induction L with
  | nil =>
    intro p h
    have : p = a1 := Nat.eq_of_beq_eq_true h
    subst this
    rw [max_eq_left hta, Bin_self, Bin_self]; simp
  | cons P L ih =>
    intro p h
    simp only [adjOK, Bool.and_eq_true, add'] at h
    obtain ⟨⟨⟨⟨h2, h3⟩, h4⟩, h5⟩, h6⟩ := h
    have h2 := Nat.eq_of_beq_eq_true h2; have h3 := Nat.eq_of_beq_eq_true h3; have h4 := Nat.eq_of_beq_eq_true h4
    obtain ⟨i1, i2⟩ := ih _ h6
    have hpq : p ≤ P.uc + P.uh := by omega
    refine ⟨by omega, ?_⟩
    rw [List.map_cons, List.sum_cons, i2]
    cases he : P.edge with
    | true =>
      rw [he, cond_true, Nat.ble_eq] at h5
      have e : P.R = Bin (bin_ang p) (bin_ang (P.uc + P.uh)) (la / ld) (4 / 3) := by
        unfold Piece.R edgeR; rw [he, if_pos rfl, ang_sub h2, ang_add, h3, h4]
      rw [max_eq_right h5, max_eq_right (hpq.trans h5), e, Bin_dir (ang_nn p) (ang_mono hpq) h1 hF hC (ang_mono h5) (ang_le (hta.trans ha))]
      ring
    | false =>
      rw [he, cond_false, Bool.and_eq_true, Nat.ble_eq] at h5
      have h7 := Nat.eq_of_beq_eq_true h5.1
      have e : P.R = Bin (bin_ang p) (bin_ang (P.uc + P.uh)) (la / ld) (lb / ld) := by
        unfold Piece.R Reg.R regN; rw [he, if_neg (by simp)]; dsimp only; rw [ang_sub h2, ang_add, h3, h4, h7]
      rw [max_eq_left h5.2, max_eq_left (h5.2.trans hpq), e, Bin_self, Bin_self, Bin_dir (ang_nn p) (ang_mono hpq) h1 hF hC (ang_mono i1) (ang_le ha)]
      simp only [setIntegral_empty]; ring

/-- the mean over a region -/
theorem int_nu (S : Set PQ) (F : PQ → ℝ) : ∫ y, F y ∂nu S = (volume.real S)⁻¹ * ∫ y in S, F y := by
  unfold nu ProbabilityTheory.cond
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, measureReal_def]
theorem fin_sum (L : List Piece) (f : Piece → ℝ) : ∑ j : Fin L.length, f L[j] = (L.map f).sum := by
  rw [← Fin.sum_univ_fun_getElem]; rfl

theorem binGeo_ok {tab a0 a1 la lb ld m m' : ℕ} {L : List Piece} {ew V0 V1 : ℕ} (ht : TabOK tab) (h : binGeo tab a0 a1 la lb ld m m' L ew V0 V1 = true) :
    Region (binR a0 a1 la lb ld) ∧ (V0 : ℝ) ≤ 2 ^ 40 * √3 * volume.real (binR a0 a1 la lb ld) ∧ 2 ^ 40 * √3 * volume.real (binR a0 a1 la lb ld) ≤ V1 ∧
    (∀ y ∈ binR a0 a1 la lb ld, 0 < y.1) ∧ (L.map Piece.w).sum ≤ 2 ^ 16 ∧
    (∀ P ∈ L, IsProbabilityMeasure (nu P.R) ∧ ∃ φ S SM, Law (nu P.R) S id φ ∧ P.b.OKS S ∧ Law (nu P.R) SM unitPt φ ∧ P.bM.OKS SM) ∧
    ∀ (F : PQ → ℝ), Measurable F → (∀ y, F y ∈ Set.Icc (0 : ℝ) 1) →
      |∫ y, F y ∂nu (binR a0 a1 la lb ld) - ∑ j : Fin L.length, ((L[j]).w : ℝ) / 2 ^ 16 * ∫ y, F y ∂nu (L[j]).R| ≤ ew / 2 ^ 30 := by
  simp only [binGeo, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, hadj⟩, hA, hmix⟩, hall⟩ := h
  have hP := fun P hP => piece_ok ht (chkAll_ok hall P hP)
  have hd : (0 : ℝ) < ld := by exact_mod_cast c5
  have hla : (1 : ℝ) ≤ la / ld := by rw [le_div_iff₀ hd, one_mul]; exact_mod_cast c6
  have hlb : (la : ℝ) / ld ≤ lb / ld := by gcongr
  have hhi : (lb : ℝ) / ld ≤ 4 / 3 := by
    rw [div_le_div_iff₀ hd (by norm_num)]
    have : ((3 * lb : ℕ) : ℝ) ≤ ((4 * ld : ℕ) : ℝ) := by exact_mod_cast c8
    push_cast at this; linarith
  have q0 : (0 : ℝ) < la / ld := by linarith
  have q1 : (0 : ℝ) < lb / ld := by linarith
  have m256 : m ≤ 256 := by omega
  have t256 : m' ≤ 256 := by omega
  obtain ⟨gU, gD⟩ := gap_ok (hi := (lb : ℝ) / ld) ht c1 m256 q0 hlb
  obtain ⟨xU, xD⟩ := gap_ok (hi := (4 / 3 : ℝ)) ht c2 t256 q1 hhi
  have xD := xD (sec2_le (ang_nn _) (ang_le t256))
  have hBin : binR a0 a1 la lb ld = Bin (bin_ang a0) (bin_ang a1) (la / ld) (lb / ld) := rfl
  set B := binR a0 a1 la lb ld with hB
  set G := Bin (bin_ang a0) (bin_ang m) (la / ld) (lb / ld) with hGd
  set X := Bin (bin_ang m) (bin_ang m') (lb / ld) (4 / 3) with hXd
  -- the identity of the parts
  have key : ∀ (F : PQ → ℝ), Measurable F → ∀ C : ℝ, (∀ y, |F y| ≤ C) → ∫ y in B, F y = (L.map fun P => ∫ y in P.R, F y).sum - (∫ y in X, F y) + ∫ y in G, F y := by
    intro F hF C hC
    have s1 := (adj_ok c4 c3 q0 hF hC L m hadj).2
    rw [max_eq_right c2, Bin_lev (ang_nn m) q0 hF hC (ang_le t256) hlb hhi] at s1
    rw [s1, hBin, Bin_dir (ang_nn a0) (ang_mono c1) q0 hF hC (ang_mono (c2.trans c3)) (ang_le c4),
      Bin_dir (ang_nn m) (ang_mono c2) q0 hF hC (ang_mono c3) (ang_le c4)]
    ring
  have vol := key (fun _ => 1) measurable_const 1 (by simp)
  simp only [setIntegral_const, smul_eq_mul, mul_one] at vol
  -- the areas
  have gD' : ((cond (below (entry tab m) lb ld) (gapD tab a0 m la ld) 0 : ℕ) : ℝ) ≤ 2 ^ 40 * √3 * volume.real G := by
    cases hb : below (entry tab m) lb ld with
    | false => rw [cond_false]; push_cast; positivity
    | true => rw [cond_true]; exact gD (below_ok ht m256 hb)
  clear gD
  generalize (cond (below (entry tab m) lb ld) (gapD tab a0 m la ld) 0 : ℕ) = G0 at *
  generalize gapU tab a0 m la ld = G1 at *
  generalize gapD tab m m' lb ld = X0 at *
  generalize gapU tab m m' lb ld = X1 at *
  simp only [areaOK, mixOK, Bool.and_eq_true, Nat.ble_eq, add', mul', sub', sumG_eq] at hA hmix
  obtain ⟨⟨a1', a2⟩, a3⟩ := hA
  obtain ⟨w1, w2⟩ := hmix
  have h3 : (0 : ℝ) < √3 := by positivity
  have s0 : ((L.map Piece.v0).sum : ℝ) ≤ 2 ^ 40 * √3 * (L.map fun P => volume.real P.R).sum := by
    rw [Nat.cast_list_sum, List.map_map, ← List.sum_map_mul_left]
    exact List.sum_le_sum fun P h => (hP P h).2.1
  have s1 : 2 ^ 40 * √3 * (L.map fun P => volume.real P.R).sum ≤ ((L.map Piece.v1).sum : ℝ) := by
    rw [Nat.cast_list_sum, List.map_map, ← List.sum_map_mul_left]
    exact List.sum_le_sum fun P h => (hP P h).2.2.1
  have a2' : (V0 : ℝ) + X1 ≤ (L.map Piece.v0).sum + G0 := by exact_mod_cast a2
  have a3' : ((L.map Piece.v1).sum : ℝ) + G1 ≤ V1 + X0 := by exact_mod_cast a3
  have volK := congrArg (fun z => 2 ^ 40 * √3 * z) vol
  beta_reduce at volK
  rw [mul_add, mul_sub] at volK
  have V0le : (V0 : ℝ) ≤ 2 ^ 40 * √3 * volume.real B := by linarith
  have leV1 : 2 ^ 40 * √3 * volume.real B ≤ V1 := by linarith
  have V0pos : (1 : ℝ) ≤ V0 := by exact_mod_cast a1'
  have Bpos : 0 < volume.real B := by
    by_contra hn
    have : 2 ^ 40 * √3 * volume.real B ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 hn)
    linarith
  have memB := fun y => mem_Bin (y := y) (hi := (lb : ℝ) / ld) (ang_nn a0) (ang_le c4) q0
  refine ⟨⟨hBin ▸ measurableSet_Bin _ _ _ _ (ang_nn a0) (ang_le c4), fun y hy => hy.1, fun y hy => hla.trans hy.2.1, fun y hy => hy.2.2.1.trans_le hhi, fun h0 => ?_⟩, V0le, leV1,
    fun y hy => ((memB y).1 hy).2.2.2.1, w1.trans (by norm_num), fun P h => ⟨(hP P h).1.isProbabilityMeasure, (hP P h).2.2.2⟩, fun F hF h01 => ?_⟩
  · rw [measureReal_def, h0] at Bpos; simp at Bpos
  have hC : ∀ y, |F y| ≤ 1 := fun y => by rw [abs_of_nonneg (h01 y).1]; exact (h01 y).2
  have part : ∀ S : Set PQ, volume S ≠ ⊤ → 0 ≤ ∫ y in S, F y ∧ ∫ y in S, F y ≤ volume.real S := by
    intro S hS
    refine ⟨integral_nonneg fun y => (h01 y).1, ?_⟩
    have := setIntegral_mono (μ := volume) (s := S) (int_on hF hC hS) (integrableOn_const hS (C := (1 : ℝ))) fun y => (h01 y).2
    simpa using this
  obtain ⟨p1, p2⟩ := part G (Bin_fin _ _ _ _)
  obtain ⟨p3, p4⟩ := part X (Bin_fin _ _ _ _)
  have hR : ∀ P ∈ L, 0 < volume.real P.R := fun P h => by
    have r := (hP P h).1
    exact ENNReal.toReal_pos r.pos (PartA2.ne_top_of_subset r.hex)
  have m01 : ∀ P ∈ L, ∫ y, F y ∂nu P.R ∈ Set.Icc (0 : ℝ) 1 := fun P h => by
    have r := (hP P h).1
    obtain ⟨b1, b2⟩ := part P.R (PartA2.ne_top_of_subset r.hex)
    have v := hR P h
    rw [int_nu, inv_mul_eq_div]
    exact ⟨by positivity, (div_le_one v).2 b2⟩
  have sumw : (L.map fun P => (P.w : ℝ) / 2 ^ 16).sum = (((L.map Piece.w).sum : ℕ) : ℝ) / 2 ^ 16 := by
    simp only [div_eq_mul_inv]
    rw [List.sum_map_mul_right, Nat.cast_list_sum, List.map_map]; rfl
  have hm := mix_real (n := L.length) (a := fun j => volume.real (L[j]).R) (m := fun j => ∫ y, F y ∂nu (L[j]).R) (w := fun j => ((L[j]).w : ℝ) / 2 ^ 16)
    (A := volume.real B) (E := (ew : ℝ) / 2 ^ 30) Bpos (fun j => m01 _ (List.getElem_mem _)) p3 p4 p1 p2 (by rw [fin_sum L fun P => volume.real P.R]; exact vol)
    ?_ ?_
  · rw [int_nu B, inv_mul_eq_div, key F hF 1 hC]
    convert hm using 5
    rw [fin_sum L fun P => volume.real P.R * ∫ y, F y ∂nu P.R]
    refine congrArg (· - ∫ y in X, F y) (congrArg List.sum (List.map_congr_left fun P h => ?_))
    have := hR P h
    rw [int_nu]; field_simp
  · rw [fin_sum L fun P => (P.w : ℝ) / 2 ^ 16, sumw, div_le_one (by positivity : (0 : ℝ) < 2 ^ 16)]
    exact_mod_cast w1
  · rw [fin_sum L fun P => (P.w : ℝ) / 2 ^ 16, sumw, fin_sum L fun P => max ((P.w : ℝ) / 2 ^ 16 - volume.real P.R / volume.real B) 0]
    have V1pos : (0 : ℝ) < V1 := by linarith
    have n1 : (L.map fun P => max ((P.w : ℝ) / 2 ^ 16 - volume.real P.R / volume.real B) 0).sum ≤ ((L.map fun P => P.w * V1 - 65536 * P.v0).sum : ℝ) / (65536 * V1) := by
      rw [Nat.cast_list_sum, List.map_map, div_eq_mul_inv, ← List.sum_map_mul_right]
      refine List.sum_le_sum fun P h => max_le ?_ (by dsimp only [Function.comp]; positivity)
      have a := (hP P h).2.1
      have r := hR P h
      have q : (P.v0 : ℝ) / V1 ≤ volume.real P.R / volume.real B := by
        rw [div_le_div_iff₀ V1pos Bpos]
        have : (P.v0 : ℝ) * (2 ^ 40 * √3 * volume.real B) ≤ (2 ^ 40 * √3 * volume.real P.R) * V1 := mul_le_mul a leV1 (by positivity) (by positivity)
        have hp : 0 < 2 ^ 40 * √3 := by positivity
        refine le_of_mul_le_mul_left ?_ hp
        linarith
      have b := sub_ge (P.w * V1) (65536 * P.v0)
      dsimp only [Function.comp]
      rw [← div_eq_mul_inv]
      refine le_trans ?_ (div_le_div_of_nonneg_right b (by positivity))
      push_cast
      rw [sub_div, mul_div_mul_right _ _ V1pos.ne', mul_div_mul_left _ _ (by norm_num : (65536 : ℝ) ≠ 0)]
      norm_num at q ⊢; linarith
    have n2 : volume.real X / volume.real B ≤ X1 / V0 := by
      rw [div_le_div_iff₀ Bpos (by linarith)]
      have : (2 ^ 40 * √3 * volume.real X) * V0 ≤ X1 * (2 ^ 40 * √3 * volume.real B) := mul_le_mul xU V0le (by positivity) (by positivity)
      have hp : 0 < 2 ^ 40 * √3 := by positivity
      refine le_of_mul_le_mul_left ?_ hp
      linarith
    have w2' := (Nat.cast_le (α := ℝ)).2 w2
    rw [Nat.cast_add, Nat.cast_add] at w2'
    simp only [Nat.cast_mul] at w2'
    rw [Nat.cast_sub w1] at w2'
    refine (add_le_add (add_le_add n1 n2) le_rfl).trans ?_
    generalize ((L.map fun P => P.w * V1 - 65536 * P.v0).sum : ℕ) = N at *
    generalize (L.map Piece.w).sum = W at *
    have V0p : (0 : ℝ) < V0 := by linarith
    rw [show (N : ℝ) / (65536 * V1) + X1 / V0 + (1 - W / 2 ^ 16) = (1073741824 * X1 * V1 + 16384 * N * V0 + 16384 * (65536 - W) * (V0 * V1)) / (2 ^ 30 * (V0 * V1)) by
      field_simp; ring, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast at w2'
    have : (0 : ℝ) < 2 ^ 30 := by positivity
    calc _ ≤ (ew * (V0 * V1) : ℝ) * 2 ^ 30 := mul_le_mul_of_nonneg_right w2' this.le
      _ = _ := by ring
end SigmaFifteen.Num
