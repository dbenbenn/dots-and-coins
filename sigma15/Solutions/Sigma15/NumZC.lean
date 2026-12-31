import Solutions.Sigma15.NumZCS
import Solutions.Sigma15.NumZ3
import Solutions.Sigma15.NumCell
/-!
# The integer checker: strings of one bin on the first cell of distances
The strings are claimed at the positive distances of the cell only (`S4.SpecP`, `StoredP`).
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs Rule

/-- as `Stored`, at the positive distances of the cell -/
def StoredP (n : ℕ) (C : Cell) (R : Set PQ) (a : Fin 2) (L : ℕ) : Prop := (S4.load (mkFmtS n 64) L).SpecP (mkFmtS n 64) C fun p i => dig (nu R) n (fam R a (C.rr p)) i
theorem S4.Spec.toP {F : Fmt} {s : S4} {a : ℝ → ℤ → ℝ} (h : s.Spec F a) (C : Cell) : s.SpecP F C a := ⟨a, h, fun _ _ _ _ => rfl⟩
theorem Stored.toP {n : ℕ} {C : Cell} {R : Set PQ} {a : Fin 2} {L : ℕ} (h : Stored n C R a L) : StoredP n C R a L := S4.Spec.toP h C
theorem S4.SpecP.congr {F : Fmt} {s : S4} {C : Cell} {a b : ℝ → ℤ → ℝ} (h : s.SpecP F C a) (e : ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 < C.rr p → ∀ i, a p i = b p i) : s.SpecP F C b := by
  obtain ⟨a', h, h'⟩ := h
  exact ⟨a', h, fun p hp h0 i => (h' p hp h0 i).trans (e p hp h0 i)⟩

/-- mixtures, at the positive distances -/
theorem mix_specP {F : Fmt} (hF : F.OK) {C : Cell} (L : List (ℕ × S4)) (d : ℕ → ℝ → ℤ → ℝ) (hL : ∀ j (hj : j < L.length), (L[j]).2.SpecP F C (d j)) (hw : (L.map Prod.fst).sum ≤ 2 ^ 16)
    {e : ℕ} (he : e ≤ 2 ^ 47) {a : ℝ → ℤ → ℝ} (ha : ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 < C.rr p → ∀ i, |a p i - ∑ j : Fin L.length, ((L[j]).1 : ℝ) / 2 ^ 16 * d j p i| ≤ e / F.T)
    (h4 : s4OK F (S4.mix F e (L.foldr (fun x t => S4.addw x.1 x.2 t) S4.zero)) = true) : (S4.mix F e (L.foldr (fun x t => S4.addw x.1 x.2 t) S4.zero)).SpecP F C a := by
  classical
  choose d' h1 h2 using hL
  let D : ℕ → ℝ → ℤ → ℝ := fun j => if hj : j < L.length then d' j hj else fun _ _ => 0
  have hD : ∀ j (hj : j < L.length), D j = d' j hj := fun j hj => dif_pos hj
  refine ⟨fun p i => if 0 < C.rr p then a p i else ∑ j : Fin L.length, ((L[j]).1 : ℝ) / 2 ^ 16 * D j p i, mix_spec hF L D (fun j hj => by rw [hD j hj]; exact h1 j hj) hw he (fun p hp i => ?_) h4,
    fun p _ h0 i => if_pos h0⟩
  split_ifs with h0
  · convert ha p hp h0 i using 6 with j
    rw [hD j j.2, h2 j j.2 p hp h0 i]
  · rw [sub_self, abs_zero]; positivity
/-- differences, at the positive distances -/
theorem diff_specP {F : Fmt} (hF : F.OK) {C : Cell} {s t : S4} {a a' : ℝ → ℤ → ℝ} (hs : s.SpecP F C a) (ht : t.SpecP F C a')
    (h4 : s4OK F (S4.diff F s t) = true) : (S4.diff F s t).SpecP F C fun p i => a p i - a' p i := by
  obtain ⟨b, h1, e1⟩ := hs; obtain ⟨b', h2, e2⟩ := ht
  exact ⟨_, diff_spec hF h1 h2 h4, fun p hp h0 i => by simp only [e1 p hp h0 i, e2 p hp h0 i]⟩
theorem stored_specP {F : Fmt} (hF : F.OK) {C : Cell} {s : S4} {L : ℕ} {a : ℝ → ℤ → ℝ} (hs : s.SpecP F C a) (hL : L < 2 ^ (64 * F.n)) (h : stOK F s L F.n 0 = true) :
    (S4.load (mkFmtS F.n 64) L).SpecP (mkFmtS F.n 64) C a := by
  obtain ⟨b, h1, e1⟩ := hs
  exact ⟨b, stored_spec hF h1 hL h, e1⟩

theorem pieces0OK_iff {tab : ℕ} {C : Cell} {F : Fmt} {LL : List (Box × ℕ × Bool × Reg0H)} (h : pieces0OK tab C F LL = true) :
    ∀ x ∈ LL, x.2.2.1 = true ∧ region0OK tab x.1 C F x.2.2.2.hs x.2.2.2.he x.2.2.2.m = true ∧ s4OK F (region0 tab x.1 C F x.2.2.2.hs x.2.2.2.he x.2.2.2.m) = true := by
  induction LL with
  | nil => simp
  | cons y L ih =>
    simp only [pieces0OK, Bool.and_eq_true] at h
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩
    · exact ih h.2 x hx

theorem mix_cell0 {tab : ℕ} {R : Set PQ} (hR : Region R) {L : List Piece} {ew : ℕ} (ht : TabOK tab) (hw : (L.map Piece.w).sum ≤ 2 ^ 16) (g : Piece → Box) (nr : Piece → Reg0H → Bool)
    {E : PQ → PQ} (hE : Measurable E) {C : Cell}
    (hL : ∀ P ∈ L, IsProbabilityMeasure (nu P.R) ∧ (∃ φ S, Law (nu P.R) S E φ ∧ (g P).OKS S) ∧ ∀ h, nr P h = true → (nu P.R).real {y | Near C (E y)} ≤ h.m / 2 ^ 20)
    (hm : ∀ (F : PQ → ℝ), Measurable F → (∀ y, F y ∈ Set.Icc (0 : ℝ) 1) →
      |∫ y, F y ∂nu R - ∑ j : Fin L.length, ((L[j]).w : ℝ) / 2 ^ 16 * ∫ y, F y ∂nu (L[j]).R| ≤ ew / 2 ^ 30)
    {F : Fmt} {e : ℕ} {hs : List Reg0H} (hC : C.OK0) (hF : F.OK) (hl : hs.length = L.length) (he : ew * F.T ≤ e * 2 ^ 30)
    (he' : e ≤ 2 ^ 47) (h : pieces0OK tab C F ((L.zip hs).map fun x => (g x.1, x.1.w, nr x.1 x.2, x.2)) = true)
    (h4 : s4OK F (mix0 tab C F e ((L.zip hs).map fun x => (g x.1, x.1.w, nr x.1 x.2, x.2))) = true) :
    (mix0 tab C F e ((L.zip hs).map fun x => (g x.1, x.1.w, nr x.1 x.2, x.2))).SpecP F C fun p i => dN (nu R) F.n E (C.rr p) i := by
  have := hR.isProbabilityMeasure
  have hT : (0 : ℝ) < F.T := by exact_mod_cast hF.T_pos
  set LL := (L.zip hs).map fun x => (g x.1, x.1.w, nr x.1 x.2, x.2) with hLL
  have hlen : LL.length = L.length := by simp [hLL, hl]
  have hO := pieces0OK_iff h
  let rg : Box × ℕ × Bool × Reg0H → S4 := fun x => region0 tab x.1 C F x.2.2.2.hs x.2.2.2.he x.2.2.2.m
  have e1 : mix0 tab C F e LL = S4.mix F e ((LL.map fun x => (x.2.1, rg x)).foldr (fun x t => S4.addw x.1 x.2 t) S4.zero) := by
    unfold mix0; exact congrArg _ (List.foldr_map (f := fun x : Box × ℕ × Bool × Reg0H => (x.2.1, rg x)) (g := fun x t => S4.addw x.1 x.2 t)).symm
  have hlen' : (LL.map fun x => (x.2.1, rg x)).length = L.length := by rw [List.length_map, hlen]
  have get : ∀ j (hj : j < L.length), LL[j]'(hlen ▸ hj) = (g L[j], (L[j]).w, nr L[j] (hs[j]'(hl ▸ hj)), hs[j]'(hl ▸ hj)) := fun j hj => by simp [hLL]
  rw [e1]; rw [e1] at h4
  refine mix_specP hF _ (fun j p i => if hj : j < L.length then dN (nu (L[j]).R) F.n E (C.rr p) i else 0) ?_ ?_ he' ?_ h4
  · intro j hj
    have hj' : j < L.length := hlen' ▸ hj
    obtain ⟨hp, ⟨φ, S, hLa, hb⟩, hn⟩ := hL _ (List.getElem_mem hj')
    have hm := hO _ (List.getElem_mem (hlen.symm ▸ hj' : j < LL.length))
    rw [get j hj'] at hm
    have := region0_sound ht hb hLa hC hF (hn _ hm.1) hm.2.1 hm.2.2
    simp only [List.getElem_map, get j hj', hj', dif_pos]
    exact this
  · rw [List.map_map]
    have : LL.map (Prod.fst ∘ fun x => (x.2.1, rg x)) = L.map Piece.w := by
      rw [hLL, List.map_map]
      conv_rhs => rw [← List.map_fst_zip (l₁ := L) (l₂ := hs) (by omega), List.map_map]
      rfl
    rw [this]; exact hw
  · intro p _ _ i
    have key := dig_mix (n := F.n) (fun j : Fin L.length => (hL _ (List.getElem_mem j.2)).1) hm hE (C.rr p) i
    have es : (∑ j : Fin (LL.map fun x => (x.2.1, rg x)).length, ((((LL.map fun x => (x.2.1, rg x))[j]).1 : ℕ) : ℝ) / 2 ^ 16 *
        (if hj : (j : ℕ) < L.length then dN (nu (L[(j : ℕ)]).R) F.n E (C.rr p) i else 0)) = ∑ j : Fin L.length, ((L[j]).w : ℝ) / 2 ^ 16 * dN (nu (L[j]).R) F.n E (C.rr p) i := by
      refine Fintype.sum_equiv (finCongr hlen') _ _ fun j => ?_
      have hj' : (j : ℕ) < L.length := hlen' ▸ j.2
      simp only [Fin.getElem_fin, List.getElem_map, get _ hj', hj', dif_pos, finCongr_apply, Fin.val_cast]
    rw [es]
    refine key.trans ?_
    rw [div_le_div_iff₀ (by positivity) hT]
    exact_mod_cast he

/-- a checked piece lies between two directions -/
theorem piece_bin {tab : ℕ} {P : Piece} (h : P.chk tab = true) : ∃ u₀ u₁ lo hi : ℝ, P.R ⊆ Bin u₀ u₁ lo hi ∧ 0 ≤ u₀ ∧ u₀ ≤ u₁ ∧ u₁ ≤ Real.pi / 6 ∧ u₁ - u₀ ≤ 2 * (2 * Real.pi * P.uh / NA) := by
  have a : 1 ≤ P.uh ∧ P.uh ≤ P.uc ∧ P.uc + P.uh ≤ 256 := by
    unfold Piece.chk at h
    cases he : P.edge with
    | true =>
      rw [he, cond_true] at h
      simp only [edgeChk, Bool.and_eq_true, Nat.ble_eq] at h
      exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2⟩
    | false =>
      rw [he, cond_false] at h
      simp only [regChk, Bool.and_eq_true, Nat.ble_eq] at h
      exact ⟨h.1.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.2⟩
  obtain ⟨g0, g1, g01⟩ := ang_ok a.1 a.2.1 a.2.2
  have w : 2 * Real.pi * ((P.uc : ℝ) + P.uh) / NA - 2 * Real.pi * ((P.uc : ℝ) - P.uh) / NA ≤ 2 * (2 * Real.pi * P.uh / NA) := le_of_eq (by ring)
  unfold Piece.R
  split_ifs
  · exact ⟨_, _, _, _, le_rfl, g0, g01.le, g1, w⟩
  · exact ⟨_, _, _, _, le_rfl, g0, g01.le, g1, w⟩

/-- what `binGeo` gives for the two families of boxes -/
theorem pieces0_ok {tab : ℕ} (ht : TabOK tab) {L : List Piece} (h : chkAll tab L = true) (C : Cell) : ∀ P ∈ L,
    (∀ h, nearN C P h = true → (nu P.R).real {y | Near C (id y)} ≤ h.m / 2 ^ 20) ∧ ∀ h, nearM C P h = true → (nu P.R).real {y | Near C (unitPt y)} ≤ h.m / 2 ^ 20 := by
  intro P hP
  have hc := chkAll_ok h P hP
  obtain ⟨hR, hv, -, φ, S, SM, l1, b1, l2, b2⟩ := piece_ok ht hc
  have := hR.isProbabilityMeasure
  refine ⟨fun h hn => ?_, fun h hn => nearOK_sound b2 l2 hn⟩
  unfold nearN at hn
  cases hs : h.strip with
  | false => rw [hs, cond_false] at hn; exact nearOK_sound b1 l1 hn
  | true =>
    rw [hs, cond_true, Bool.and_eq_true, Nat.ble_eq] at hn
    obtain ⟨u₀, u₁, lo, hi, s, g0, g01, g1, w⟩ := piece_bin hc
    exact stripOK_sound hR s g0 g01 g1 w hv hn.1 hn.2

/-- **The first cell of distances, one bin.** -/
theorem cell0N_sound {tab a0 a1 la lb ld m m' : ℕ} {L : List Piece} {ew V0 V1 : ℕ} (ht : TabOK tab) (hG : binGeo tab a0 a1 la lb ld m m' L ew V0 V1 = true)
    {C : Cell} {F : Fmt} {e LN : ℕ} {hs : List Reg0H} (hC : C.OK0) (hF : F.OK) (hl : hs.length = L.length) (he : ew * F.T ≤ e * 2 ^ 30)
    (h : cell0N tab C F e ((L.zip hs).map fun x => (x.1.b, x.1.w, nearN C x.1 x.2, x.2)) LN = true) : StoredP F.n C (binR a0 a1 la lb ld) 1 LN := by
  have hN := pieces0_ok ht (L := L) (by simp only [binGeo, Bool.and_eq_true] at hG; exact hG.2) C
  obtain ⟨hR, -, -, -, hw, hL, hm⟩ := binGeo_ok ht hG
  simp only [cell0N, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩ := h
  have h5' : e ≤ 2 ^ 47 := (Nat.le_of_ble_eq_true h5).trans (by decide)
  have := mix_cell0 hR ht hw Piece.b (nearN C) measurable_id (C := C)
    (fun P hP => ⟨(hL P hP).1, by obtain ⟨-, φ, S, SM, a, b, -, -⟩ := hL P hP; exact ⟨φ, S, a, b⟩, (hN P hP).1⟩) hm hC hF hl he h5' h1 h2
  have := stored_specP hF this (lt_shl h4) h3
  unfold StoredP
  simpa only [dN_fam hR] using this

theorem cell0DN_sound {tab a0 a1 la lb ld m m' : ℕ} {L : List Piece} {ew V0 V1 : ℕ} (ht : TabOK tab) (hG : binGeo tab a0 a1 la lb ld m m' L ew V0 V1 = true)
    {C : Cell} {F : Fmt} {e LN LD : ℕ} {hs hs' : List Reg0H} (hC : C.OK0) (hF : F.OK) (hl : hs.length = L.length) (hl' : hs'.length = L.length)
    (he : ew * F.T ≤ e * 2 ^ 30)
    (h : cell0DN tab C F e ((L.zip hs).map fun x => (x.1.b, x.1.w, nearN C x.1 x.2, x.2)) ((L.zip hs').map fun x => (x.1.bM, x.1.w, nearM C x.1 x.2, x.2)) LN LD = true) :
    StoredP F.n C (binR a0 a1 la lb ld) 1 LN ∧ StoredP F.n C (binR a0 a1 la lb ld) 0 LD := by
  have hN := pieces0_ok ht (L := L) (by simp only [binGeo, Bool.and_eq_true] at hG; exact hG.2) C
  obtain ⟨hR, -, -, hpos, hw, hL, hm⟩ := binGeo_ok ht hG
  simp only [cell0DN, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h1'⟩, ⟨⟨h2, h3⟩, h2'⟩, h6, h7⟩, h4⟩, h4'⟩, h5⟩ := h
  have h5' : e ≤ 2 ^ 47 := (Nat.le_of_ble_eq_true h5).trans (by decide)
  have hN' := mix_cell0 hR ht hw Piece.b (nearN C) measurable_id (C := C)
    (fun P hP => ⟨(hL P hP).1, by obtain ⟨-, φ, S, SM, a, b, -, -⟩ := hL P hP; exact ⟨φ, S, a, b⟩, (hN P hP).1⟩) hm hC hF hl he h5' h1 h2
  have hM := mix_cell0 hR ht hw Piece.bM (nearM C) measurable_unitPt (C := C)
    (fun P hP => ⟨(hL P hP).1, by obtain ⟨-, φ, S, SM, -, -, a, b⟩ := hL P hP; exact ⟨φ, SM, a, b⟩, (hN P hP).2⟩) hm hC hF hl' he h5' h1' h2'
  have hD := diff_specP hF hM hN' h6
  have a := stored_specP hF hN' (lt_shl h4) h3
  have b := stored_specP hF hD (lt_shl h4') h7
  unfold StoredP
  refine ⟨by simpa only [dN_fam hR] using a, b.congr fun p hp h0 i => ?_⟩
  exact (dD_fam hR hpos (show 0 < F.n by have := hF.n64; omega) h0 i).symm
end SigmaFifteen.Num
