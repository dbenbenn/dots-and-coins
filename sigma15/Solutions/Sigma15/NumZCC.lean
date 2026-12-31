import Solutions.Sigma15.NumZCCS
import Solutions.Sigma15.NumZC
import Solutions.Sigma15.NumColG
/-!
# The integer checker: strings of a bin that is an exact union of pieces, on the first cell of distances
The strings are claimed at the positive distances of the cell only.
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs Rule

/-- `LawOK` with a bound of the points near an edge, checked by `nr` -/
def LawOK0 (C : Cell) (R : Set PQ) (E0 : PQ → PQ) (b : Box) (nr : Reg0H → Bool) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (E : Ω → PQ) (φ : Ω → ℝ × ℝ) (S : Set (PQ × ℝ × ℝ)), IsProbabilityMeasure μ ∧ Law μ S E φ ∧ b.OKS S ∧ μ.map E = (nu R).map E0 ∧
    ∀ h, nr h = true → μ.real {ω | Near C (E ω)} ≤ h.m / 2 ^ 20

/-- a checked piece lies between two directions -/
theorem pc_bin {tab ld : ℕ} {P : Pc} (h : P.chk tab ld = true) : ∃ u₀ u₁ lo hi : ℝ, P.R ld ⊆ Bin u₀ u₁ lo hi ∧ 0 ≤ u₀ ∧ u₀ ≤ u₁ ∧ u₁ ≤ Real.pi / 6 ∧ u₁ - u₀ ≤ 2 * (2 * Real.pi * P.uh / NA) := by
  have a : 1 ≤ P.uh ∧ P.uh ≤ P.uc ∧ P.uc + P.uh ≤ 256 := by
    unfold Pc.chk at h
    cases h2 : Nat.beq P.kind 2 with
    | true =>
      rw [h2, cond_true] at h
      simp only [blobChk, Bool.and_eq_true, Nat.ble_eq] at h
      exact ⟨h.1.1.1.1.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.1.1.1.2⟩
    | false =>
      rw [h2, cond_false, Bool.and_eq_true] at h
      have h := h.2
      unfold Piece.chk at h
      cases he : (P.toP ld).edge with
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
  unfold Pc.R
  split_ifs
  · exact ⟨_, _, _, _, le_rfl, g0, g01.le, g1, w⟩
  · unfold binR
    rw [Nat.cast_sub a.2.1, Nat.cast_add]
    exact ⟨_, _, _, _, le_rfl, g0, g01.le, g1, w⟩

theorem pc0_ok {tab ld : ℕ} (ht : TabOK tab) {P : Pc} (h : P.chk tab ld = true) (C : Cell) :
    LawOK0 C (P.R ld) id P.b (nearNC C P) ∧ LawOK0 C (P.R ld) unitPt P.bM (nearMC C P) := by
  obtain ⟨hR, hv, -, ⟨Ω, i, μ, E, φ, S, p, l, o, m⟩, ⟨Ω', i', μ', E', φ', S', p', l', o', m'⟩⟩ := pc_ok ht h
  refine ⟨⟨Ω, i, μ, E, φ, S, p, l, o, m, fun h' hn => ?_⟩, ⟨Ω', i', μ', E', φ', S', p', l', o', m', fun h' hn => nearOK_sound o' l' hn⟩⟩
  unfold nearNC at hn
  cases hs : h'.strip with
  | false => rw [hs, cond_false] at hn; exact nearOK_sound o l hn
  | true =>
    rw [hs, cond_true, Bool.and_eq_true, Nat.ble_eq] at hn
    obtain ⟨u₀, u₁, lo, hi, s, g0, g01, g1, w⟩ := pc_bin h
    have := stripOK_sound hR s g0 g01 g1 w hv hn.1 hn.2
    rw [Measure.map_id] at m
    rw [← m, map_measureReal_apply l.meas (measurable_near C)] at this
    exact this

/-- `mixC_spec` at the positive distances -/
theorem mixC_specP {F : Fmt} (hF : F.OK) {C : Cell} (L : List (ℕ × S4)) (d : ℕ → ℝ → ℤ → ℝ) (hL : ∀ j (hj : j < L.length), (L[j]).2.SpecP F C (d j)) (hw : (L.map Prod.fst).sum ≤ 2 ^ 16)
    (h4 : s4OK F (S4.mixC F (L.foldr (fun x t => S4.addw x.1 x.2 t) S4.zero)) = true) :
    (S4.mixC F (L.foldr (fun x t => S4.addw x.1 x.2 t) S4.zero)).SpecP F C fun p i => ∑ j : Fin L.length, ((L[j]).1 : ℝ) / 2 ^ 16 * d j p i := by
  classical
  choose d' h1 h2 using hL
  let D : ℕ → ℝ → ℤ → ℝ := fun j => if hj : j < L.length then d' j hj else fun _ _ => 0
  have hD : ∀ j (hj : j < L.length), D j = d' j hj := fun j hj => dif_pos hj
  refine ⟨_, mixC_spec hF L D (fun j hj => by rw [hD j hj]; exact h1 j hj) hw h4, fun p hp h0 i => Finset.sum_congr rfl fun j _ => ?_⟩
  rw [hD j j.2, h2 j j.2 p hp h0 i]
theorem LaneBd.lan_le_one {F : Fmt} (hF : F.OK) {a : ℕ} (h : LaneBd F a F.T) (i : ℤ) : lan F a i ≤ 1 := by
  obtain ⟨x, hx⟩ := h.pk hF
  have hT : (0 : ℝ) < F.T := by exact_mod_cast hF.T_pos
  rw [hx.lan hF (hF.T_le.trans_lt (by norm_num)) i, div_le_one hT]
  exact_mod_cast hx.le i
/-- the strings also describe digits that are between 0 and 1 where nothing is claimed -/
theorem S4.SpecP.unit {F : Fmt} (hF : F.OK) {C : Cell} {s : S4} {A : ℝ → ℤ → ℝ} (h : s.SpecP F C A) :
    ∃ A', s.Spec F A' ∧ (∀ p ∈ Set.Icc (0 : ℝ) 1, 0 < C.rr p → ∀ i, A' p i = A p i) ∧ ∀ p ∈ Set.Icc (0 : ℝ) 1, ¬ 0 < C.rr p → ∀ i, A' p i ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨a, h, e⟩ := h
  classical
  refine ⟨fun p i => if 0 < C.rr p then a p i else (1 - p) * lan F s.m0 i + p * lan F s.m1 i, ⟨h.m0, h.m1, h.dl, h.rs, fun p hp => ?_⟩,
    fun p hp h0 i => (if_pos h0).trans (e p hp h0 i), fun p hp h0 i => ?_⟩
  · by_cases h0 : 0 < C.rr p
    · simpa only [if_pos h0] using h.dec p hp
    · simp only [if_neg h0]
      exact ⟨fun _ => 0, fun _ => 0, fun _ => rfl, fun i => ⟨by simp, by rw [abs_zero]; exact lan_nonneg _ _ _, by rw [abs_zero]; exact lan_nonneg _ _ _⟩⟩
  · dsimp only
    rw [if_neg h0]
    have a0 := lan_nonneg F s.m0 i; have a1 := lan_nonneg F s.m1 i
    have b0 := h.m0.lan_le_one hF i; have b1 := h.m1.lan_le_one hF i
    have := hp.1; have := sub_nonneg.2 hp.2
    constructor <;> nlinarith
/-- `sharp_spec` at the positive distances -/
theorem sharp_specP {F : Fmt} (hF : F.OK) {C : Cell} {s : S4} {A a : ℝ → ℤ → ℝ} (h : s.SpecP F C A) {e et : ℕ} (he : e ≤ 2 ^ 46) (het : et ≤ 2 ^ 40)
    (h1 : ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 < C.rr p → ∀ i, |a p i - A p i| ≤ e / F.T) (h2 : ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 < C.rr p → ∀ i, |a p i - A p i| ≤ et / 2 ^ 30 * A p i)
    (h3 : ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 < C.rr p → ∀ i, |a p i - A p i| ≤ et / 2 ^ 30 * (1 - A p i))
    (h4 : s4OK F (s.sharp F e et) = true) : (s.sharp F e et).SpecP F C a := by
  classical
  obtain ⟨A', hA, e1, e2⟩ := h.unit hF
  have key : ∀ (f : ℝ → ℝ) (_ : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x), (∀ p ∈ Set.Icc (0 : ℝ) 1, 0 < C.rr p → ∀ i, |a p i - A p i| ≤ f (A p i)) →
      ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ i, |(if 0 < C.rr p then a p i else A' p i) - A' p i| ≤ f (A' p i) := by
    intro f hf h p hp i
    split_ifs with h0
    · rw [e1 p hp h0 i]; exact h p hp h0 i
    · rw [sub_self, abs_zero]; exact hf _ (e2 p hp h0 i)
  exact ⟨fun p i => if 0 < C.rr p then a p i else A' p i,
    sharp_spec hF hA he het (key (fun _ => e / F.T) (fun _ _ => by positivity) h1) (key (fun x => et / 2 ^ 30 * x) (fun x hx => mul_nonneg (by positivity) hx.1) h2)
      (key (fun x => et / 2 ^ 30 * (1 - x)) (fun x hx => mul_nonneg (by positivity) (sub_nonneg.2 hx.2)) h3) h4, fun p _ h0 i => if_pos h0⟩

theorem mix_colP {tab : ℕ} {R : Set PQ} {ld : ℕ} {L : List Pc} {ew et : ℕ} (hc : ColOK R ld L ew et) (ht : TabOK tab) (g : Pc → Box) (nr : Pc → Reg0H → Bool) {E : PQ → PQ} (hE : Measurable E)
    {C : Cell} (hL : ∀ P ∈ L, LawOK0 C (P.R ld) E (g P) (nr P))
    {F : Fmt} {e : ℕ} {hs : List Reg0H} (hC : C.OK0) (hF : F.OK) (hl : hs.length = L.length) (he : ew * F.T ≤ e * 2 ^ 30)
    (he' : e ≤ 2 ^ 46) (het : et ≤ 2 ^ 40) (h : pieces0OK tab C F ((L.zip hs).map fun x => (g x.1, x.1.w, nr x.1 x.2, x.2)) = true)
    (h4 : s4OK F (mixC0 tab C F ((L.zip hs).map fun x => (g x.1, x.1.w, nr x.1 x.2, x.2))) = true)
    (h5 : s4OK F ((mixC0 tab C F ((L.zip hs).map fun x => (g x.1, x.1.w, nr x.1 x.2, x.2))).sharp F e et) = true) :
    ((mixC0 tab C F ((L.zip hs).map fun x => (g x.1, x.1.w, nr x.1 x.2, x.2))).sharp F e et).SpecP F C fun p i => dN (nu R) F.n E (C.rr p) i := by
  have := hc.reg.isProbabilityMeasure
  have hT : (0 : ℝ) < F.T := by exact_mod_cast hF.T_pos
  set LL := (L.zip hs).map fun x => (g x.1, x.1.w, nr x.1 x.2, x.2) with hLL
  have hlen : LL.length = L.length := by simp [hLL, hl]
  have hO := pieces0OK_iff h
  let rg : Box × ℕ × Bool × Reg0H → S4 := fun x => region0 tab x.1 C F x.2.2.2.hs x.2.2.2.he x.2.2.2.m
  have e1 : mixC0 tab C F LL = S4.mixC F ((LL.map fun x => (x.2.1, rg x)).foldr (fun x t => S4.addw x.1 x.2 t) S4.zero) := by
    unfold mixC0; exact congrArg _ (List.foldr_map (f := fun x : Box × ℕ × Bool × Reg0H => (x.2.1, rg x)) (g := fun x t => S4.addw x.1 x.2 t)).symm
  have hlen' : (LL.map fun x => (x.2.1, rg x)).length = L.length := by rw [List.length_map, hlen]
  have get : ∀ j (hj : j < L.length), LL[j]'(hlen ▸ hj) = (g L[j], (L[j]).w, nr L[j] (hs[j]'(hl ▸ hj)), hs[j]'(hl ▸ hj)) := fun j hj => by simp [hLL]
  let A : ℝ → ℤ → ℝ := fun p i => ∑ j : Fin L.length, ((L[j]).w : ℝ) / 2 ^ 16 * dN (nu ((L[j]).R ld)) F.n E (C.rr p) i
  have hMix : (mixC0 tab C F LL).SpecP F C A := by
    rw [e1]; rw [e1] at h4
    have hh := mixC_specP hF (C := C) _ (fun j p i => if hj : j < L.length then dN (nu ((L[j]).R ld)) F.n E (C.rr p) i else 0) ?_ ?_ h4
    have es : ∀ p i, (∑ j : Fin (LL.map fun x => (x.2.1, rg x)).length, ((((LL.map fun x => (x.2.1, rg x))[j]).1 : ℕ) : ℝ) / 2 ^ 16 *
          (if hj : (j : ℕ) < L.length then dN (nu ((L[(j : ℕ)]).R ld)) F.n E (C.rr p) i else 0)) = A p i := fun p i => by
      refine Fintype.sum_equiv (finCongr hlen') _ _ fun j => ?_
      have hj' : (j : ℕ) < L.length := hlen' ▸ j.2
      simp only [Fin.getElem_fin, List.getElem_map, get _ hj', hj', dif_pos, finCongr_apply, Fin.val_cast]
    · simp only [es] at hh; exact hh
    · intro j hj
      have hj' : j < L.length := hlen' ▸ hj
      obtain ⟨Ω, _, μ, G, φ, S, hP, hLa, hb, hmap, hn⟩ := hL _ (List.getElem_mem hj')
      have hm := hO _ (List.getElem_mem (hlen.symm ▸ hj' : j < LL.length))
      rw [get j hj'] at hm
      have := region0_sound ht hb hLa hC hF (hn _ hm.1) hm.2.1 hm.2.2
      simp only [List.getElem_map, get j hj', hj', dif_pos]
      simp only [dN_law hLa.meas, hmap, ← dN_law hE] at this
      exact this
    · rw [List.map_map]
      have : LL.map (Prod.fst ∘ fun x => (x.2.1, rg x)) = L.map Pc.w := by
        rw [hLL, List.map_map]
        conv_rhs => rw [← List.map_fst_zip (l₁ := L) (l₂ := hs) (by omega), List.map_map]
        rfl
      rw [this]; exact hc.w.le
  have hν : ∀ j : Fin L.length, IsProbabilityMeasure (nu ((L[j]).R ld)) := fun j => (hc.law _ (List.getElem_mem j.2)).1
  refine sharp_specP hF hMix he' het (fun p _ _ i => ?_) (fun p _ _ i => ?_) (fun p _ _ i => ?_) h5
  · have := dig_mixL (n := F.n) hν (α := ew / 2 ^ 30) (β := 0) (fun G hG h01 => by have := (hc.mean G hG h01).1; simpa using this) (ind01 (C.rr p) hE) i
    rw [zero_mul, add_zero] at this
    refine this.trans ?_
    rw [div_le_div_iff₀ (by positivity) hT]
    exact_mod_cast he
  · have := dig_mixL (n := F.n) hν (α := 0) (β := et / 2 ^ 30) (fun G hG h01 => by have := (hc.mean G hG h01).2.1; rwa [zero_add]) (ind01 (C.rr p) hE) i
    rwa [zero_add] at this
  · have := dig_mixL (n := F.n) hν (α := et / 2 ^ 30) (β := -(et / 2 ^ 30)) (fun G hG h01 => by have := (hc.mean G hG h01).2.2; rw [mul_sub, mul_one] at this; rw [neg_mul]; exact this) (ind01 (C.rr p) hE) i
    refine this.trans (le_of_eq ?_)
    simp only [A, dN]; ring

/-- **The first cell of distances, one bin.** -/
theorem cell0Ns_sound {tab a0 a1 la lb ld : ℕ} {L : List Pc} {ew et : ℕ} (ht : TabOK tab) (hG : ColOK (binR a0 a1 la lb ld) ld L ew et) (hP : ∀ P ∈ L, P.chk tab ld = true)
    {C : Cell} {F : Fmt} {e LN : ℕ} {hs : List Reg0H} (hC : C.OK0) (hF : F.OK) (hl : hs.length = L.length) (he : ew * F.T ≤ e * 2 ^ 30)
    (h : cell0Ns tab C F e et ((L.zip hs).map fun x => (x.1.b, x.1.w, nearNC C x.1 x.2, x.2)) LN = true) : StoredP F.n C (binR a0 a1 la lb ld) 1 LN := by
  simp only [cell0Ns, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2, h2', h3⟩, h4⟩, h5⟩, h6⟩ := h
  have := mix_colP hG ht Pc.b (nearNC C) measurable_id (fun P h => (pc0_ok ht (hP P h) C).1) hC hF hl he (Nat.le_of_ble_eq_true h5) (Nat.le_of_ble_eq_true h6) h1 h2 h2'
  have := stored_specP hF this (lt_shl h4) h3
  unfold StoredP
  simpa only [dN_fam hG.reg] using this

theorem cell0DNs_sound {tab a0 a1 la lb ld : ℕ} {L : List Pc} {ew et : ℕ} (ht : TabOK tab) (hG : ColOK (binR a0 a1 la lb ld) ld L ew et) (hP : ∀ P ∈ L, P.chk tab ld = true)
    {C : Cell} {F : Fmt} {e LN LD : ℕ} {hs hs' : List Reg0H} (hC : C.OK0) (hF : F.OK) (hl : hs.length = L.length) (hl' : hs'.length = L.length) (he : ew * F.T ≤ e * 2 ^ 30)
    (h : cell0DNs tab C F e et ((L.zip hs).map fun x => (x.1.b, x.1.w, nearNC C x.1 x.2, x.2)) ((L.zip hs').map fun x => (x.1.bM, x.1.w, nearMC C x.1 x.2, x.2)) LN LD = true) :
    StoredP F.n C (binR a0 a1 la lb ld) 1 LN ∧ StoredP F.n C (binR a0 a1 la lb ld) 0 LD := by
  simp only [cell0DNs, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h1'⟩, ⟨h2, h2'⟩, ⟨⟨h3, h3'⟩, h8⟩, h9, h10⟩, h4⟩, h4'⟩, h5⟩, h6⟩ := h
  have hN := mix_colP hG ht Pc.b (nearNC C) measurable_id (fun P h => (pc0_ok ht (hP P h) C).1) hC hF hl he (Nat.le_of_ble_eq_true h5) (Nat.le_of_ble_eq_true h6) h1 h2 h3
  have hM := mix_colP hG ht Pc.bM (nearMC C) measurable_unitPt (fun P h => (pc0_ok ht (hP P h) C).2) hC hF hl' he (Nat.le_of_ble_eq_true h5) (Nat.le_of_ble_eq_true h6) h1' h2' h8
  have hD := diff_specP hF hM hN h9
  have a := stored_specP hF hN (lt_shl h4) h3'
  have b := stored_specP hF hD (lt_shl h4') h10
  unfold StoredP
  refine ⟨by simpa only [dN_fam hG.reg] using a, b.congr fun p hp h0 i => ?_⟩
  exact (dD_fam hG.reg hG.pos (show 0 < F.n by have := hF.n64; omega) h0 i).symm

theorem BinC.pcs {tab : ℕ} {g : GridD} {b : BinC} (h : b.chk tab g = true) : ∀ P ∈ b.P, P.chk tab (4096 * g.ld) = true := by
  simp only [BinC.chk, colGeo, Bool.and_eq_true] at h
  exact pcAll_ok h.2
theorem cellCN0_ok {tab : ℕ} {g : GridD} {b : BinC} (ht : TabOK tab) (hb : b.chk tab g = true) {n : ℕ} {C : Cell} {hs : List Reg0H} {LN : ℕ} (hC : C.OK0) (hn : fmtRC n = true)
    (h : cellCN0 tab n C b hs LN = true) : StoredP n C (g.R (b.l, b.j)) 1 LN ∧ (S4.load (mkFmtS n 64) LN).small (mkFmtS n 64) = true := by
  simp only [cellCN0, Bool.and_eq_true, Nat.beq_eq] at h
  rw [GridD.R, ← binR_smul _ _ _ _ _ (show 0 < 4096 by norm_num)]
  exact ⟨cell0Ns_sound ht (BinC.ok ht hb).1 (BinC.pcs hb) hC (fmtRC_ok hn).1 h.1.2 (ew_le _ _) h.1.1, h.2⟩
theorem cellCD0_ok {tab : ℕ} {g : GridD} {b : BinC} (ht : TabOK tab) (hb : b.chk tab g = true) {n : ℕ} {C : Cell} {hs hm : List Reg0H} {LN LD : ℕ} (hC : C.OK0) (hn : fmtRC n = true)
    (h : cellCD0 tab n C b hs hm LN LD = true) :
    (StoredP n C (g.R (b.l, b.j)) 1 LN ∧ (S4.load (mkFmtS n 64) LN).small (mkFmtS n 64) = true) ∧
    (StoredP n C (g.R (b.l, b.j)) 0 LD ∧ (S4.load (mkFmtS n 64) LD).small (mkFmtS n 64) = true) := by
  simp only [cellCD0, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  rw [GridD.R, ← binR_smul _ _ _ _ _ (show 0 < 4096 by norm_num)]
  have := cell0DNs_sound ht (BinC.ok ht hb).1 (BinC.pcs hb) hC (fmtRC_ok hn).1 h2 h3 (ew_le _ _) h1
  exact ⟨⟨this.1, h4⟩, this.2, h5⟩
end SigmaFifteen.Num
