import Solutions.Sigma15.NumFinS
import Solutions.Sigma15.NumBin
import Solutions.Sigma15.NumMix
import Solutions.Sigma15.NumReg2
import Solutions.Sigma15.NumEdge
/-!
# The integer checker: strings of one bin on one cell of distances
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs Rule

theorem Cell.OK.pos {C : Cell} (hC : C.OK) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) : 0 < C.rr p := by
  obtain ⟨rc, rho, a1, a2, a3, a4, rfl⟩ := hC
  have e1 : ((mkCell rc rho).rl : ℝ) = rc - rho := by simp only [mkCell, sub']; push_cast [Nat.cast_sub (show rho ≤ rc by omega)]; ring
  have e2 : ((mkCell rc rho).rp : ℝ) = rc + rho := by simp [mkCell]
  have b1 : (1 : ℝ) ≤ rho := by exact_mod_cast a1
  have b2 : (rho : ℝ) + 1 ≤ rc := by exact_mod_cast a3
  unfold Cell.rr Cell.r0 Cell.r1; rw [e1, e2]
  have h1 : (0 : ℝ) < (rc - rho) / 2 ^ 28 := div_pos (by linarith) (by norm_num)
  have h2 : (0 : ℝ) < (rc + rho) / 2 ^ 28 := div_pos (by linarith) (by norm_num)
  rcases eq_or_lt_of_le hp.1 with h | h
  · rw [← h]; simpa using h1
  · have := mul_nonneg (sub_nonneg.2 hp.2) h1.le; have := mul_pos h h2; linarith
/-- The stored number `L` describes the digits of `D` (`a = 0`) or `N` (`a = 1`) in the region `R` on the cell `C` of distances. -/
def Stored (n : ℕ) (C : Cell) (R : Set PQ) (a : Fin 2) (L : ℕ) : Prop := (S4.load (mkFmtS n 64) L).Spec (mkFmtS n 64) fun p i => dig (nu R) n (fam R a (C.rr p)) i
theorem piecesOK_iff {tab : ℕ} {C : Cell} {F : Fmt} {AN : ℕ} {LL : List (Box × ℕ × RegH)} (h : piecesOK tab C F AN LL = true) :
    ∀ x ∈ LL, region2OK tab x.1 C F AN x.2.2 = true ∧ s4OK F (region2 tab x.1 C F x.2.2) = true ∧ x.2.2.cnt ≤ 512 := by
  induction LL with
  | nil => simp
  | cons y L ih =>
    simp only [piecesOK, Bool.and_eq_true, Nat.ble_eq] at h
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩
    · exact ih h.2 x hx

theorem ind01 (r : ℝ) {Ω : Type*} [MeasurableSpace Ω] {E : Ω → PQ} (hE : Measurable E) : Ind fun t ω => fN (circ r (2 * Real.pi * t)) (E ω) where
  meas := SectorAux.measurable_fN.comp (((circ_meas r).comp measurable_fst).prodMk (hE.comp measurable_snd))
  nonneg t ω := by unfold fN; split <;> norm_num
  le_one t ω := by unfold fN; split <;> norm_num
  per t ω := by rw [show circ r (2 * Real.pi * (t + 1)) = circ r (2 * Real.pi * t) by simp only [circ, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]]

/-- digits of a mixture -/
theorem dig_mix' {n k : ℕ} {μ : Measure PQ} [IsProbabilityMeasure μ] {ν : Fin k → Measure PQ} (hν : ∀ j, IsProbabilityMeasure (ν j)) {w : Fin k → ℝ} {ε : ℝ}
    (h : ∀ F : PQ → ℝ, Measurable F → (∀ y, F y ∈ Set.Icc (0 : ℝ) 1) → |∫ y, F y ∂μ - ∑ j, w j * ∫ y, F y ∂ν j| ≤ ε) {f : ℝ → PQ → ℝ} (I : Ind f) (x : ℝ) :
    |dig μ n f x - ∑ j, w j * dig (ν j) n f x| ≤ ε := by
  have key : ∀ (m : Measure PQ), IsProbabilityMeasure m → IntervalIntegrable (fun τ : ℝ => ∫ ω, f ((x + τ) / n) ω ∂m) volume 0 1 := by
    intro m hm
    have hmeas : Measurable fun τ : ℝ => ∫ ω, f ((x + τ) / n) ω ∂m := by
      have : StronglyMeasurable (Function.uncurry fun (τ : ℝ) ω => f ((x + τ) / n) ω) :=
        (I.meas.comp (((measurable_const.add measurable_fst).div_const _).prodMk measurable_snd)).stronglyMeasurable
      exact this.integral_prod_right.measurable
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun τ => ?_)
    refine (norm_integral_le_of_norm_le_const (C := 1) (Filter.Eventually.of_forall fun ω => ?_)).trans (by simp)
    rw [Real.norm_eq_abs, abs_of_nonneg (I.nonneg _ _)]; exact I.le_one _ _
  unfold dig
  generalize hg : (fun (m : Measure PQ) (τ : ℝ) => ∫ ω, f ((x + τ) / n) ω ∂m) = g at key
  have hg' : ∀ m τ, ∫ ω, f ((x + τ) / n) ω ∂m = g m τ := fun m τ => by rw [← hg]
  have key' : ∀ m, IsProbabilityMeasure m → IntervalIntegrable (g m) volume 0 1 := fun m hm => by have := key m hm; simpa only [hg'] using this
  have hb : ∀ τ, |g μ τ - ∑ j, w j * g (ν j) τ| ≤ ε := fun τ => by
    have := h (f ((x + τ) / n)) (I.meas.comp (measurable_const.prodMk measurable_id)) fun y => ⟨I.nonneg _ _, I.le_one _ _⟩
    simpa only [hg'] using this
  simp only [hg']
  have s : IntervalIntegrable (fun τ : ℝ => ∑ j, w j * g (ν j) τ) volume 0 1 := by
    have := IntervalIntegrable.sum (s := (univ : Finset (Fin k))) (fun j _ => (key' _ (hν j)).const_mul (w j))
    simpa only [Finset.sum_fn] using this
  have e : (∑ j, w j * ∫ τ in (0 : ℝ)..1, g (ν j) τ) = ∫ τ in (0 : ℝ)..1, ∑ j, w j * g (ν j) τ := by
    rw [intervalIntegral.integral_finsetSum fun j _ => (key' _ (hν j)).const_mul _]
    simp only [intervalIntegral.integral_const_mul]
  rw [e, ← intervalIntegral.integral_sub (key' _ inferInstance) s, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε) fun τ _ => ?_).trans (by simp)
  rw [Real.norm_eq_abs]; exact hb τ
theorem dig_mix {n k : ℕ} {μ : Measure PQ} [IsProbabilityMeasure μ] {ν : Fin k → Measure PQ} (hν : ∀ j, IsProbabilityMeasure (ν j)) {w : Fin k → ℝ} {ε : ℝ}
    (h : ∀ F : PQ → ℝ, Measurable F → (∀ y, F y ∈ Set.Icc (0 : ℝ) 1) → |∫ y, F y ∂μ - ∑ j, w j * ∫ y, F y ∂ν j| ≤ ε) {E : PQ → PQ} (hE : Measurable E) (r : ℝ) (i : ℤ) :
    |dN μ n E r i - ∑ j, w j * dN (ν j) n E r i| ≤ ε := dig_mix' hν h (ind01 r hE) i

theorem mix_cell {tab : ℕ} {R : Set PQ} (hR : Region R) {L : List Piece} {ew : ℕ} (ht : TabOK tab) (hw : (L.map Piece.w).sum ≤ 2 ^ 16) (g : Piece → Box) {E : PQ → PQ} (hE : Measurable E)
    (hL : ∀ P ∈ L, IsProbabilityMeasure (nu P.R) ∧ ∃ φ S, Law (nu P.R) S E φ ∧ (g P).OKS S)
    (hm : ∀ (F : PQ → ℝ), Measurable F → (∀ y, F y ∈ Set.Icc (0 : ℝ) 1) →
      |∫ y, F y ∂nu R - ∑ j : Fin L.length, ((L[j]).w : ℝ) / 2 ^ 16 * ∫ y, F y ∂nu (L[j]).R| ≤ ew / 2 ^ 30)
    {C : Cell} {F : Fmt} {AN e : ℕ} {hs : List RegH} (hC : C.OK) (hF : F.OK) (hA : annOK C AN 16384 0 = true) (hl : hs.length = L.length) (he : ew * F.T ≤ e * 2 ^ 30)
    (he' : e ≤ 2 ^ 47) (h : piecesOK tab C F AN ((L.zip hs).map fun x => (g x.1, x.1.w, x.2)) = true)
    (h4 : s4OK F (mixS tab C F e ((L.zip hs).map fun x => (g x.1, x.1.w, x.2))) = true) :
    (mixS tab C F e ((L.zip hs).map fun x => (g x.1, x.1.w, x.2))).Spec F fun p i => dN (nu R) F.n E (C.rr p) i := by
  have := hR.isProbabilityMeasure
  have hT : (0 : ℝ) < F.T := by exact_mod_cast hF.T_pos
  have hn : 0 < F.n := by have := hF.n64; omega
  set LL := (L.zip hs).map fun x => (g x.1, x.1.w, x.2) with hLL
  have hlen : LL.length = L.length := by simp [hLL, hl]
  have hO := piecesOK_iff h
  have e1 : mixS tab C F e LL = S4.mix F e ((LL.map fun x => (x.2.1, region2 tab x.1 C F x.2.2)).foldr (fun x t => S4.addw x.1 x.2 t) S4.zero) := by
    unfold mixS; exact congrArg _ (List.foldr_map (f := fun x : Box × ℕ × RegH => (x.2.1, region2 tab x.1 C F x.2.2)) (g := fun x t => S4.addw x.1 x.2 t)).symm
  have hlen' : (LL.map fun x => (x.2.1, region2 tab x.1 C F x.2.2)).length = L.length := by rw [List.length_map, hlen]
  have get : ∀ j (hj : j < L.length), LL[j]'(hlen ▸ hj) = (g L[j], (L[j]).w, hs[j]'(hl ▸ hj)) := fun j hj => by simp [hLL]
  rw [e1]; rw [e1] at h4
  refine mix_spec hF _ (fun j p i => if hj : j < L.length then dN (nu (L[j]).R) F.n E (C.rr p) i else 0) ?_ ?_ he' ?_ h4
  · intro j hj
    have hj' : j < L.length := hlen' ▸ hj
    obtain ⟨hp, φ, S, hLa, hb⟩ := hL _ (List.getElem_mem hj')
    have hm := hO _ (List.getElem_mem (hlen.symm ▸ hj' : j < LL.length))
    rw [get j hj'] at hm
    have := region2_sound ht hb hLa hC hF hA hm.2.2 hm.1 hm.2.1
    simp only [List.getElem_map, get j hj', hj', dif_pos]
    exact this
  · rw [List.map_map]
    have : LL.map (Prod.fst ∘ fun x => (x.2.1, region2 tab x.1 C F x.2.2)) = L.map Piece.w := by
      rw [hLL, List.map_map]
      conv_rhs => rw [← List.map_fst_zip (l₁ := L) (l₂ := hs) (by omega), List.map_map]
      rfl
    rw [this]; exact hw
  · intro p _ i
    have key := dig_mix (n := F.n) (fun j : Fin L.length => (hL _ (List.getElem_mem j.2)).1) hm hE (C.rr p) i
    have es : (∑ j : Fin (LL.map fun x => (x.2.1, region2 tab x.1 C F x.2.2)).length, ((((LL.map fun x => (x.2.1, region2 tab x.1 C F x.2.2))[j]).1 : ℕ) : ℝ) / 2 ^ 16 *
        (if hj : (j : ℕ) < L.length then dN (nu (L[(j : ℕ)]).R) F.n E (C.rr p) i else 0)) = ∑ j : Fin L.length, ((L[j]).w : ℝ) / 2 ^ 16 * dN (nu (L[j]).R) F.n E (C.rr p) i := by
      refine Fintype.sum_equiv (finCongr hlen') _ _ fun j => ?_
      have hj' : (j : ℕ) < L.length := hlen' ▸ j.2
      simp only [Fin.getElem_fin, List.getElem_map, get _ hj', hj', dif_pos, finCongr_apply, Fin.val_cast]
    rw [es]
    refine key.trans ?_
    rw [div_le_div_iff₀ (by positivity) hT]
    exact_mod_cast he

theorem dN_fam {R : Set PQ} (hR : Region R) (n : ℕ) (r : ℝ) (i : ℤ) : dig (nu R) n (fam R 1 r) i = dN (nu R) n id r i :=
  (dig_fam hR.meas hR.pos (PartA2.ne_top_of_subset hR.hex) n r i).1

theorem measurable_unitPt : Measurable unitPt := by
  unfold unitPt circ
  have := SectorAux.measurable_dir
  fun_prop

theorem dD_fam {R : Set PQ} (hR : Region R) (hp : ∀ y ∈ R, 0 < y.1) {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) (i : ℤ) :
    dig (nu R) n (fam R 0 r) i = dN (nu R) n unitPt r i - dN (nu R) n id r i := by
  rw [(dig_fam hR.meas hR.pos (PartA2.ne_top_of_subset hR.hex) n r i).2]
  congr 1
  exact dM_unit hR hp hn hr i

theorem stored_of {F : Fmt} (hF : F.OK) {s : S4} {L : ℕ} {a : ℝ → ℤ → ℝ} (hs : s.Spec F a) (hL : L < 2 ^ (64 * F.n)) (h : stOK F s L F.n 0 = true) :
    (S4.load (mkFmtS F.n 64) L).Spec (mkFmtS F.n 64) a := stored_spec hF hs hL h
theorem lt_shl {L n : ℕ} (h : Nat.blt L (1 <<' (64 *' n)) = true) : L < 2 ^ (64 * n) := by
  rw [Nat.blt_eq] at h; have := h
  simpa [Nat.shiftLeft_eq] using this

/-- **One cell of distances, one bin.** -/
theorem cellN_sound {tab a0 a1 la lb ld m m' : ℕ} {L : List Piece} {ew V0 V1 : ℕ} (ht : TabOK tab) (hG : binGeo tab a0 a1 la lb ld m m' L ew V0 V1 = true)
    {C : Cell} {F : Fmt} {AN e LN : ℕ} {hs : List RegH} (hC : C.OK) (hF : F.OK) (hA : annOK C AN 16384 0 = true) (hl : hs.length = L.length) (he : ew * F.T ≤ e * 2 ^ 30)
    (h : cellN tab C F AN e ((L.zip hs).map fun x => (x.1.b, x.1.w, x.2)) LN = true) : Stored F.n C (binR a0 a1 la lb ld) 1 LN := by
  obtain ⟨hR, -, -, -, hw, hL, hm⟩ := binGeo_ok ht hG
  simp only [cellN, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩ := h
  have h5' : e ≤ 2 ^ 47 := (Nat.le_of_ble_eq_true h5).trans (by decide)
  have := mix_cell hR ht hw Piece.b measurable_id (fun P hP => ⟨(hL P hP).1, by obtain ⟨-, φ, S, SM, a, b, -, -⟩ := hL P hP; exact ⟨φ, S, a, b⟩⟩) hm hC hF hA hl he h5' h1 h2
  have := stored_of hF this (lt_shl h4) h3
  unfold Stored
  simpa only [dN_fam hR] using this

theorem cellDN_sound {tab a0 a1 la lb ld m m' : ℕ} {L : List Piece} {ew V0 V1 : ℕ} (ht : TabOK tab) (hG : binGeo tab a0 a1 la lb ld m m' L ew V0 V1 = true)
    {C : Cell} {F : Fmt} {AN e LN LD : ℕ} {hs hs' : List RegH} (hC : C.OK) (hF : F.OK) (hA : annOK C AN 16384 0 = true) (hl : hs.length = L.length) (hl' : hs'.length = L.length)
    (he : ew * F.T ≤ e * 2 ^ 30)
    (h : cellDN tab C F AN e ((L.zip hs).map fun x => (x.1.b, x.1.w, x.2)) ((L.zip hs').map fun x => (x.1.bM, x.1.w, x.2)) LN LD = true) :
    Stored F.n C (binR a0 a1 la lb ld) 1 LN ∧ Stored F.n C (binR a0 a1 la lb ld) 0 LD := by
  obtain ⟨hR, -, -, hpos, hw, hL, hm⟩ := binGeo_ok ht hG
  simp only [cellDN, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h1'⟩, ⟨⟨h2, h3⟩, h2'⟩, h6, h7⟩, h4⟩, h4'⟩, h5⟩ := h
  have h5' : e ≤ 2 ^ 47 := (Nat.le_of_ble_eq_true h5).trans (by decide)
  have hN := mix_cell hR ht hw Piece.b measurable_id (fun P hP => ⟨(hL P hP).1, by obtain ⟨-, φ, S, SM, a, b, -, -⟩ := hL P hP; exact ⟨φ, S, a, b⟩⟩) hm hC hF hA hl he h5' h1 h2
  have hM := mix_cell hR ht hw Piece.bM measurable_unitPt (fun P hP => ⟨(hL P hP).1, by obtain ⟨-, φ, S, SM, -, -, a, b⟩ := hL P hP; exact ⟨φ, SM, a, b⟩⟩) hm hC hF hA hl' he h5' h1' h2'
  have hD := diff_spec hF hM hN h6
  have a := stored_of hF hN (lt_shl h4) h3
  have b := stored_of hF hD (lt_shl h4') h7
  unfold Stored
  refine ⟨by simpa only [dN_fam hR] using a, ⟨b.m0, b.m1, b.dl, b.rs, fun p hp => ?_⟩⟩
  have := b.dec p hp
  simpa only [dD_fam hR hpos (show 0 < F.n by have := hF.n64; omega) (hC.pos hp)] using this
end SigmaFifteen.Num
