import Solutions.Sigma15.NumSharp
import Solutions.Sigma15.NumColS
import Solutions.Sigma15.NumCell
/-!
# The integer checker: strings of a bin that is an exact union of pieces
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs Rule

theorem dig_mixL {n k : ℕ} {μ : Measure PQ} [IsProbabilityMeasure μ] {ν : Fin k → Measure PQ} (hν : ∀ j, IsProbabilityMeasure (ν j)) {w : Fin k → ℝ} {α β : ℝ}
    (h : ∀ F : PQ → ℝ, Measurable F → (∀ y, F y ∈ Set.Icc (0 : ℝ) 1) → |∫ y, F y ∂μ - ∑ j, w j * ∫ y, F y ∂ν j| ≤ α + β * ∑ j, w j * ∫ y, F y ∂ν j) {f : ℝ → PQ → ℝ} (I : Ind f) (x : ℝ) :
    |dig μ n f x - ∑ j, w j * dig (ν j) n f x| ≤ α + β * ∑ j, w j * dig (ν j) n f x := by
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
  have hb : ∀ τ, |g μ τ - ∑ j, w j * g (ν j) τ| ≤ α + β * ∑ j, w j * g (ν j) τ := fun τ => by
    have := h (f ((x + τ) / n)) (I.meas.comp (measurable_const.prodMk measurable_id)) fun y => ⟨I.nonneg _ _, I.le_one _ _⟩
    simpa only [hg'] using this
  simp only [hg']
  have s : IntervalIntegrable (fun τ : ℝ => ∑ j, w j * g (ν j) τ) volume 0 1 := by
    have := IntervalIntegrable.sum (s := (univ : Finset (Fin k))) (fun j _ => (key' _ (hν j)).const_mul (w j))
    simpa only [Finset.sum_fn] using this
  have e : (∑ j, w j * ∫ τ in (0 : ℝ)..1, g (ν j) τ) = ∫ τ in (0 : ℝ)..1, ∑ j, w j * g (ν j) τ := by
    rw [intervalIntegral.integral_finsetSum fun j _ => (key' _ (hν j)).const_mul _]
    simp only [intervalIntegral.integral_const_mul]
  rw [e, ← intervalIntegral.integral_sub (key' _ inferInstance) s]
  have c := (intervalIntegrable_const (μ := volume) (a := (0 : ℝ)) (b := 1) (c := α)).add (s.const_mul β)
  have e2 : (∫ τ in (0 : ℝ)..1, (α + β * ∑ j, w j * g (ν j) τ)) = α + β * ∫ τ in (0 : ℝ)..1, ∑ j, w j * g (ν j) τ := by
    rw [intervalIntegral.integral_add intervalIntegrable_const (s.const_mul β), intervalIntegral.integral_const_mul]; simp
  rw [← e2]
  exact (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans (intervalIntegral.integral_mono zero_le_one ((key' _ inferInstance).sub s).abs c hb)

/-- the digits only depend on the law of the point -/
theorem dN_law {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Ω → PQ} (hE : Measurable E) (n : ℕ) (r : ℝ) (i : ℤ) : dN μ n E r i = dN (μ.map E) n id r i := by
  unfold dN dig
  congr 1; funext τ
  rw [integral_map hE.aemeasurable]
  · rfl
  · exact ((ind01 r measurable_id).meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable

/-- What the check of the pieces of a bin gives -/
structure ColOK (R : Set PQ) (ld : ℕ) (L : List Pc) (ew et : ℕ) : Prop where
  reg : Region R
  pos : ∀ y ∈ R, 0 < y.1
  w : (L.map Pc.w).sum = 2 ^ 16
  law : ∀ P ∈ L, IsProbabilityMeasure (nu (P.R ld)) ∧ LawOK (P.R ld) id P.b ∧ LawOK (P.R ld) unitPt P.bM
  mean : ∀ F : PQ → ℝ, Measurable F → (∀ y, F y ∈ Set.Icc (0 : ℝ) 1) →
    |∫ y, F y ∂nu R - ∑ j : Fin L.length, ((L[j]).w : ℝ) / 2 ^ 16 * ∫ y, F y ∂nu ((L[j]).R ld)| ≤ ew / 2 ^ 30 ∧
    |∫ y, F y ∂nu R - ∑ j : Fin L.length, ((L[j]).w : ℝ) / 2 ^ 16 * ∫ y, F y ∂nu ((L[j]).R ld)| ≤ et / 2 ^ 30 * ∑ j : Fin L.length, ((L[j]).w : ℝ) / 2 ^ 16 * ∫ y, F y ∂nu ((L[j]).R ld) ∧
    |∫ y, F y ∂nu R - ∑ j : Fin L.length, ((L[j]).w : ℝ) / 2 ^ 16 * ∫ y, F y ∂nu ((L[j]).R ld)| ≤ et / 2 ^ 30 * (1 - ∑ j : Fin L.length, ((L[j]).w : ℝ) / 2 ^ 16 * ∫ y, F y ∂nu ((L[j]).R ld))

theorem mix_col {tab : ℕ} {R : Set PQ} {ld : ℕ} {L : List Pc} {ew et : ℕ} (hc : ColOK R ld L ew et) (ht : TabOK tab) (g : Pc → Box) {E : PQ → PQ} (hE : Measurable E)
    (hL : ∀ P ∈ L, LawOK (P.R ld) E (g P))
    {C : Cell} {F : Fmt} {AN e : ℕ} {hs : List RegH} (hC : C.OK) (hF : F.OK) (hA : annOK C AN 16384 0 = true) (hl : hs.length = L.length) (he : ew * F.T ≤ e * 2 ^ 30)
    (he' : e ≤ 2 ^ 46) (het : et ≤ 2 ^ 40) (h : piecesOK tab C F AN ((L.zip hs).map fun x => (g x.1, x.1.w, x.2)) = true)
    (h4 : s4OK F (mixCS tab C F ((L.zip hs).map fun x => (g x.1, x.1.w, x.2))) = true)
    (h5 : s4OK F ((mixCS tab C F ((L.zip hs).map fun x => (g x.1, x.1.w, x.2))).sharp F e et) = true) :
    ((mixCS tab C F ((L.zip hs).map fun x => (g x.1, x.1.w, x.2))).sharp F e et).Spec F fun p i => dN (nu R) F.n E (C.rr p) i := by
  have := hc.reg.isProbabilityMeasure
  have hT : (0 : ℝ) < F.T := by exact_mod_cast hF.T_pos
  have hn : 0 < F.n := by have := hF.n64; omega
  set LL := (L.zip hs).map fun x => (g x.1, x.1.w, x.2) with hLL
  have hlen : LL.length = L.length := by simp [hLL, hl]
  have hO := piecesOK_iff h
  have e1 : mixCS tab C F LL = S4.mixC F ((LL.map fun x => (x.2.1, region2 tab x.1 C F x.2.2)).foldr (fun x t => S4.addw x.1 x.2 t) S4.zero) := by
    unfold mixCS; exact congrArg _ (List.foldr_map (f := fun x : Box × ℕ × RegH => (x.2.1, region2 tab x.1 C F x.2.2)) (g := fun x t => S4.addw x.1 x.2 t)).symm
  have hlen' : (LL.map fun x => (x.2.1, region2 tab x.1 C F x.2.2)).length = L.length := by rw [List.length_map, hlen]
  have get : ∀ j (hj : j < L.length), LL[j]'(hlen ▸ hj) = (g L[j], (L[j]).w, hs[j]'(hl ▸ hj)) := fun j hj => by simp [hLL]
  let A : ℝ → ℤ → ℝ := fun p i => ∑ j : Fin L.length, ((L[j]).w : ℝ) / 2 ^ 16 * dN (nu ((L[j]).R ld)) F.n E (C.rr p) i
  have hMix : (mixCS tab C F LL).Spec F A := by
    rw [e1]; rw [e1] at h4
    have hh := mixC_spec hF _ (fun j p i => if hj : j < L.length then dN (nu ((L[j]).R ld)) F.n E (C.rr p) i else 0) ?_ ?_ h4
    have es : ∀ p i, (∑ j : Fin (LL.map fun x => (x.2.1, region2 tab x.1 C F x.2.2)).length, ((((LL.map fun x => (x.2.1, region2 tab x.1 C F x.2.2))[j]).1 : ℕ) : ℝ) / 2 ^ 16 *
          (if hj : (j : ℕ) < L.length then dN (nu ((L[(j : ℕ)]).R ld)) F.n E (C.rr p) i else 0)) = A p i := fun p i => by
      refine Fintype.sum_equiv (finCongr hlen') _ _ fun j => ?_
      have hj' : (j : ℕ) < L.length := hlen' ▸ j.2
      simp only [Fin.getElem_fin, List.getElem_map, get _ hj', hj', dif_pos, finCongr_apply, Fin.val_cast]
    · simp only [es] at hh; exact hh
    · intro j hj
      have hj' : j < L.length := hlen' ▸ hj
      obtain ⟨Ω, _, μ, G, φ, S, hP, hLa, hb, hmap⟩ := hL _ (List.getElem_mem hj')
      have hm := hO _ (List.getElem_mem (hlen.symm ▸ hj' : j < LL.length))
      rw [get j hj'] at hm
      have := region2_sound ht hb hLa hC hF hA hm.2.2 hm.1 hm.2.1
      simp only [List.getElem_map, get j hj', hj', dif_pos]
      simp only [dN_law hLa.meas, hmap, ← dN_law hE] at this
      exact this
    · rw [List.map_map]
      have : LL.map (Prod.fst ∘ fun x => (x.2.1, region2 tab x.1 C F x.2.2)) = L.map Pc.w := by
        rw [hLL, List.map_map]
        conv_rhs => rw [← List.map_fst_zip (l₁ := L) (l₂ := hs) (by omega), List.map_map]
        rfl
      rw [this]; exact hc.w.le
  have hν : ∀ j : Fin L.length, IsProbabilityMeasure (nu ((L[j]).R ld)) := fun j => (hc.law _ (List.getElem_mem j.2)).1
  refine sharp_spec hF hMix he' het (fun p _ i => ?_) (fun p _ i => ?_) (fun p _ i => ?_) h5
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

/-- **One cell of distances, one bin.** -/
theorem cellNs_sound {tab a0 a1 la lb ld : ℕ} {L : List Pc} {ew et : ℕ} (ht : TabOK tab) (hG : ColOK (binR a0 a1 la lb ld) ld L ew et)
    {C : Cell} {F : Fmt} {AN e LN : ℕ} {hs : List RegH} (hC : C.OK) (hF : F.OK) (hA : annOK C AN 16384 0 = true) (hl : hs.length = L.length) (he : ew * F.T ≤ e * 2 ^ 30)
    (h : cellNs tab C F AN e et ((L.zip hs).map fun x => (x.1.b, x.1.w, x.2)) LN = true) : Stored F.n C (binR a0 a1 la lb ld) 1 LN := by
  simp only [cellNs, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2, h2', h3⟩, h4⟩, h5⟩, h6⟩ := h
  have := mix_col hG ht Pc.b measurable_id (fun P hP => (hG.law P hP).2.1) hC hF hA hl he (Nat.le_of_ble_eq_true h5) (Nat.le_of_ble_eq_true h6) h1 h2 h2'
  have := stored_of hF this (lt_shl h4) h3
  unfold Stored
  simpa only [dN_fam hG.reg] using this

theorem cellDNs_sound {tab a0 a1 la lb ld : ℕ} {L : List Pc} {ew et : ℕ} (ht : TabOK tab) (hG : ColOK (binR a0 a1 la lb ld) ld L ew et)
    {C : Cell} {F : Fmt} {AN e LN LD : ℕ} {hs hs' : List RegH} (hC : C.OK) (hF : F.OK) (hA : annOK C AN 16384 0 = true) (hl : hs.length = L.length) (hl' : hs'.length = L.length)
    (he : ew * F.T ≤ e * 2 ^ 30)
    (h : cellDNs tab C F AN e et ((L.zip hs).map fun x => (x.1.b, x.1.w, x.2)) ((L.zip hs').map fun x => (x.1.bM, x.1.w, x.2)) LN LD = true) :
    Stored F.n C (binR a0 a1 la lb ld) 1 LN ∧ Stored F.n C (binR a0 a1 la lb ld) 0 LD := by
  simp only [cellDNs, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h1'⟩, ⟨h2, h2'⟩, ⟨⟨h3, h3'⟩, h8⟩, h9, h10⟩, h4⟩, h4'⟩, h5⟩, h6⟩ := h
  have hN := mix_col hG ht Pc.b measurable_id (fun P hP => (hG.law P hP).2.1) hC hF hA hl he (Nat.le_of_ble_eq_true h5) (Nat.le_of_ble_eq_true h6) h1 h2 h3
  have hM := mix_col hG ht Pc.bM measurable_unitPt (fun P hP => (hG.law P hP).2.2) hC hF hA hl' he (Nat.le_of_ble_eq_true h5) (Nat.le_of_ble_eq_true h6) h1' h2' h8
  have hD := diff_spec hF hM hN h9
  have a := stored_of hF hN (lt_shl h4) h3'
  have b := stored_of hF hD (lt_shl h4') h10
  unfold Stored
  refine ⟨by simpa only [dN_fam hG.reg] using a, ⟨b.m0, b.m1, b.dl, b.rs, fun p hp => ?_⟩⟩
  have := b.dec p hp
  simpa only [dD_fam hG.reg hG.pos (show 0 < F.n by have := hF.n64; omega) (hC.pos hp)] using this
end SigmaFifteen.Num
