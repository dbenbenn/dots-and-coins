import Solutions.Sigma15.NumRg9
/-!
# The integer checker: digits of `N` from the records, and the flags
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num.Rg
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs
attribute [local irreducible] TU STEP

/-! ### Flags: the ends left out in the first pass are those of the canceling pairs -/
theorem nb_inj {d i i' : ℕ} (h : nb d i = nb d i') (h0 : 1 ≤ nb d i) : i = i' := by
  unfold nb at *; split_ifs at * <;> omega
theorem ct_fl {d ea eb : ℕ} (h : ct d ea eb ≠ 0) : (gfE ea = d + 1 ∨ gfE eb = d + 4) ∧ (gfS ea = d + 1 ∨ gfS eb = d + 4) := by
  unfold ct at h
  split_ifs at h with h1 h2 h3 h4
  · exact ⟨Or.inl h1.1, Or.inr h1.2⟩
  · exact ⟨Or.inr h2.1, Or.inl h2.2⟩
  · exact ⟨Or.inl h3.1, Or.inl h3.2⟩
  · exact ⟨Or.inr h4.1, Or.inr h4.2⟩
  · exact absurd rfl h

/-- `fl` is the flag of the end or of the start; `D` the records, `ia m`, `ib m` the two disks of the step `m` -/
theorem flags {K : ℕ} {D : ℕ → ℕ} {ib : ℕ → ℕ} {fl : ℕ → ℕ} {CE : Finset ℕ} (hm : ∀ j < K, ∀ j' < K, gi (D j) = gi (D j') → j = j')
    (hCE : ∀ m ∈ CE, m < 3 * K ∧ ib m < K ∧ gi (D (ib m)) = nb (m % 3) (gi (D (m / 3))) ∧ 1 ≤ gi (D (ib m)) ∧ (fl (D (m / 3)) = m % 3 + 1 ∨ fl (D (ib m)) = m % 3 + 4))
    (hc : CE.card = ((range K).filter fun j => fl (D j) ≠ 0).card) (g : ℕ → ℝ) :
    ∑ m ∈ CE, g (if fl (D (m / 3)) = m % 3 + 1 then D (m / 3) else D (ib m)) = ∑ j ∈ range K, if fl (D j) = 0 then 0 else g (D j) := by
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℕ, e = fun m => if fl (D (m / 3)) = m % 3 + 1 then m / 3 else ib m := ⟨_, rfl⟩
  have e1 : ∀ m, (if fl (D (m / 3)) = m % 3 + 1 then D (m / 3) else D (ib m)) = D (e m) := fun m => by rw [he]; beta_reduce; split_ifs <;> rfl
  have cs : ∀ m ∈ CE, (e m = m / 3 ∧ fl (D (e m)) = m % 3 + 1) ∨ (e m = ib m ∧ fl (D (e m)) = m % 3 + 4) := fun m hm => by
    by_cases h : fl (D (m / 3)) = m % 3 + 1
    · have : e m = m / 3 := by rw [he]; exact if_pos h
      exact Or.inl ⟨this, by rw [this]; exact h⟩
    · have : e m = ib m := by rw [he]; exact if_neg h
      exact Or.inr ⟨this, by rw [this]; exact (hCE m hm).2.2.2.2.resolve_left h⟩
  have inj : Set.InjOn e CE := by
    intro m h m' h' heq
    obtain ⟨a1, a2, a3, a4, -⟩ := hCE m h
    obtain ⟨b1, b2, b3, b4, -⟩ := hCE m' h'
    have r1 := Nat.mod_lt m (show 0 < 3 by norm_num); have r2 := Nat.mod_lt m' (show 0 < 3 by norm_num)
    rcases cs m h with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> rcases cs m' h' with ⟨c3, c4⟩ | ⟨c3, c4⟩ <;> rw [heq] at c1 c2 <;> rw [c2] at c4
    · omega
    · omega
    · omega
    · have h3 : m % 3 = m' % 3 := by omega
      have h4 : ib m = ib m' := c1.symm.trans c3
      have h5 : gi (D (m / 3)) = gi (D (m' / 3)) := by
        rw [h4, b3, ← h3] at a3
        exact (nb_inj a3 (by rw [h3, ← b3]; exact b4)).symm
      have := hm _ (by omega) _ (by omega) h5
      omega
  have sub : CE.image e ⊆ (range K).filter fun j => fl (D j) ≠ 0 := by
    intro j hj
    obtain ⟨m, h, rfl⟩ := mem_image.1 hj
    obtain ⟨a1, a2, -⟩ := hCE m h
    rw [mem_filter, mem_range]
    rcases cs m h with ⟨c1, c2⟩ | ⟨c1, c2⟩
    · exact ⟨by rw [c1]; omega, by rw [c2]; omega⟩
    · exact ⟨by rw [c1]; exact a2, by rw [c2]; omega⟩
  have im := eq_of_subset_of_card_le sub (by rw [card_image_of_injOn inj, hc])
  simp only [e1]
  rw [← sum_image (f := fun j => g (D j)) inj, im, sum_filter]
  exact sum_congr rfl fun j _ => by by_cases h : fl (D j) = 0 <;> simp [h]

/-! ### Digits of `N` from the records -/
theorem st_turn {n : ℕ} (σ R φ r : ℝ) (t : ℕ) : st n σ R (φ + 2 * Real.pi * t) r = st n σ R φ r + n * t ∧ en n σ R (φ + 2 * Real.pi * t) r = en n σ R φ r + n * t := by
  have := Real.pi_pos
  unfold st en; constructor <;> field_simp <;> ring
theorem cen_abs {F : Fmt} (hF : F.OK) {C : Cell} {Y : Set PQ} {g t : ℕ} (h : GR F C Y g) (ht : t ≤ 1) {y : PQ} (hy : y ∈ Y) :
    |cen (gi g) (gsl g) (geh g) y + 2 * Real.pi * t| ≤ 2 * Real.pi * ((MW : ℕ) - 1) - Real.pi / 2 := by
  obtain ⟨h1, h2⟩ := h.cen_mem hF hy
  have hp := Real.pi_pos; have hT := TU_pos
  have a0 : 0 ≤ rad (gsl g) := by unfold rad; positivity
  have a1 : (geh g : ℝ) ≤ 26 / 10 * TU := by
    have h3 : 10 * geh g ≤ 26 * TU := by
      have := geh_lt g
      have : 10 * 17592186044416 ≤ 26 * TU := by norm_num [TU, NA, STEP]
      omega
    have : (10 : ℝ) * geh g ≤ 26 * TU := by exact_mod_cast h3
    linarith
  have a2 : rad (geh g) ≤ 26 / 10 * (2 * Real.pi) := by
    have := rad_le.2 a1; rw [← rad_TU]; refine this.trans (le_of_eq ?_); unfold rad; ring
  have ht : (t : ℝ) ≤ 1 := by exact_mod_cast ht
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have b1 : 2 * Real.pi * t ≤ 2 * Real.pi := by nlinarith
  have b2 : 0 ≤ 2 * Real.pi * t := by positivity
  rw [abs_le]; norm_num [MW]; constructor <;> linarith

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {E : Ω → PQ} {Y : Set PQ} {C : Cell} {F : Fmt}
/-- **Digits of `N`** from the records `D j` of the disks and the pairs `m ∈ PK`: `m % 3` direction, `m / 3` first disk, `ib m` second disk, `T m` whole turns. -/
theorem dN_records (hR : Pts μ E Y) (hF : F.OK) (hC : C.OK) {K : ℕ} {D ib : ℕ → ℕ} {T : ℕ → ℕ × ℕ} (hg : ∀ j < K, GR F C Y (D j)) (hm : ∀ j < K, ∀ j' < K, gi (D j) = gi (D j') → j = j')
    (hbd : ∀ j < K, annIn C (gi (D j)) = true)
    {PK : Finset ℕ} (hPK : ∀ m, m ∈ PK ↔ m < 3 * K ∧ ∃ j < K, gi (D j) = nb (m % 3) (gi (D (m / 3)))) (hib : ∀ m ∈ PK, ib m < K ∧ gi (D (ib m)) = nb (m % 3) (gi (D (m / 3))))
    (hT : ∀ m ∈ PK, PairF C Y (D (m / 3)) (D (ib m)) (T m).1 (T m).2) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hcov : ∀ y ∈ Y, ∀ α, ∀ l : ℤ × ℤ, nsq (circ (C.rr p) α + latPt l.1 l.2 - y) ≤ nsq y → ∃ j < K, ptI (gi (D j)) = l) (i : ℤ) :
    dN μ F.n E (C.rr p) i = 1 - ∑ j ∈ range K, (dE F C μ E (D j) p i - dB F C μ E (D j) p i) + ∑ m ∈ PK, LS F C μ E (D (m / 3)) (D (ib m)) (T m).1 (T m).2 p i := by
  classical
  have hn : 0 < F.n := by have := hF.n64; omega
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℤ × ℤ, f = fun j => ptI (gi (D j)) := ⟨_, rfl⟩
  have hfa : ∀ j, f j = ptI (gi (D j)) := fun j => by rw [hf]
  have fi : Set.InjOn f (range K) := by
    intro j hj j' hj' h
    rw [hfa, hfa] at h
    exact hm j (mem_range.1 hj) j' (mem_range.1 hj') (ptI_inj h)
  obtain ⟨q, hq⟩ : ∃ q : ℕ → (ℤ × ℤ) × (ℤ × ℤ), q = fun m => (f (m / 3), f (ib m)) := ⟨_, rfl⟩
  have hqa : ∀ m, q m = (f (m / 3), f (ib m)) := fun m => by rw [hq]
  have h3 : ∀ m ∈ PK, m / 3 < K := fun m h => by have := ((hPK m).1 h).1; omega
  have qd : ∀ m ∈ PK, f (ib m) = ((f (m / 3)).1 + (dir (m % 3)).1, (f (m / 3)).2 + (dir (m % 3)).2) := fun m h => by
    rw [hfa, hfa, (hib m h).2, ptI_nb (ann_bd hC (hbd _ (h3 m h))) (Nat.mod_lt _ (by norm_num))]
  have qi : Set.InjOn q PK := by
    intro m h m' h' e
    rw [hqa, hqa, Prod.mk.injEq] at e
    have e1 := fi (by simpa using h3 m h) (by simpa using h3 m' h') e.1
    have e2 := e.2
    rw [qd m h, qd m' h', e1, Prod.mk.injEq] at e2
    have e3 := dir_inj (Nat.mod_lt m (by norm_num)) (Nat.mod_lt m' (by norm_num)) (Prod.ext (by linarith [e2.1]) (by linarith [e2.2]))
    omega
  obtain ⟨u, hu⟩ : ∃ u : ℤ × ℤ → ℕ, ∀ j < K, u (f j) = j := ⟨Function.invFunOn f (range K), fun j hj => fi.leftInvOn_invFunOn (by simpa using hj)⟩
  obtain ⟨w, hw⟩ : ∃ w : (ℤ × ℤ) × (ℤ × ℤ) → ℕ, ∀ m ∈ PK, w (q m) = m := ⟨Function.invFunOn q PK, fun m hm => qi.leftInvOn_invFunOn hm⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ → PQ → ℝ, c = fun g => cen (gi g) (gsl g) (geh g) := ⟨_, rfl⟩
  have hcm : ∀ g, Measurable (c g) := fun g => by rw [hc]; exact measurable_cen _ _ _
  have hcs : ∀ j y, y - latPt (f j).1 (f j).2 = circ (Rn (f j) y) (c (D j) y) := fun j y => by rw [hfa, hc]; exact cen_spec _ _ _ _
  have turn : ∀ (R φ : ℝ) (t : ℕ), circ R (φ + 2 * Real.pi * t) = circ R φ := fun R φ t => by
    unfold circ
    rw [show φ + 2 * Real.pi * t = φ + (t : ℕ) * (2 * Real.pi) by ring, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  have key := dig_fN' (M := MW) hR hn (hC.rrr_mem hp).2.2 ((range K).image f) (fun y hy α l h => by
      obtain ⟨j, hj, e⟩ := hcov y hy α l h
      exact mem_image.2 ⟨j, mem_range.2 hj, by rw [hfa]; exact e⟩)
    (fun l => c (D (u l))) (fun l _ => hcm _) (fun l hl y _ => by
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hl
      rw [hu j (mem_range.1 hj)]; exact hcs j y)
    (fun l hl y hy => by
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hl
      have := cen_abs hF (hg j (mem_range.1 hj)) (Nat.zero_le 1) hy
      rw [hu j (mem_range.1 hj), hc]; simpa using this)
    (PK.image q) (fun r hr => by
      obtain ⟨m, h, rfl⟩ := mem_image.1 hr
      rw [hqa]
      refine ⟨mem_image.2 ⟨_, mem_range.2 (h3 m h), rfl⟩, mem_image.2 ⟨_, mem_range.2 (hib m h).1, rfl⟩, fun e => ?_, fun h' => ?_⟩
      · have e : f (m / 3) = f (ib m) := e
        rw [qd m h] at e
        refine dir_ne (m % 3) (Prod.ext ?_ ?_)
        · have := congrArg Prod.fst e; dsimp only at this; linarith
        · have := congrArg Prod.snd e; dsimp only at this; linarith
      · obtain ⟨m', h', e⟩ := mem_image.1 h'
        rw [hqa, Prod.mk.injEq] at e
        have e2 := qd m' h'
        rw [e.1, e.2, qd m h] at e2
        refine dir_neg (m % 3) (m' % 3) ⟨?_, ?_⟩
        · have := congrArg Prod.fst e2; dsimp only at this; linarith
        · have := congrArg Prod.snd e2; dsimp only at this; linarith)
    (fun a ha b hb hab hd => by
      obtain ⟨j, hj, rfl⟩ := mem_image.1 ha
      obtain ⟨j', hj', rfl⟩ := mem_image.1 hb
      rw [mem_range] at hj hj'
      have mk : ∀ j < K, ∀ j' < K, ∀ d < 3, f j' = ((f j).1 + (dir d).1, (f j).2 + (dir d).2) → (f j, f j') ∈ PK.image q := by
        intro j hj j' hj' d hd e
        have a1 : (3 * j + d) / 3 = j := by omega
        have a2 : (3 * j + d) % 3 = d := by omega
        have e' : gi (D j') = nb d (gi (D j)) := ptI_inj (by rw [ptI_nb (ann_bd hC (hbd _ hj)) hd, ← hfa, ← hfa, e])
        have hM : 3 * j + d ∈ PK := (hPK _).2 ⟨by omega, j', hj', by rw [a1, a2]; exact e'⟩
        refine mem_image.2 ⟨_, hM, ?_⟩
        rw [hqa, a1, Prod.mk.injEq]
        refine ⟨rfl, ?_⟩
        rw [qd _ hM, a1, a2, e]
      obtain ⟨d, hd, e | e⟩ := dir_of_near hab hd
      · exact Or.inl (mk j hj j' hj' d hd e)
      · exact Or.inr (mk j' hj' j hj d hd e))
    (fun r y => c (D (w r / 3)) y + 2 * Real.pi * (T (w r)).1) (fun r y => c (D (ib (w r))) y + 2 * Real.pi * (T (w r)).2)
    (fun r _ => ⟨(hcm _).add_const _, (hcm _).add_const _⟩) (fun r hr y hy => by
      obtain ⟨m, h, rfl⟩ := mem_image.1 hr
      rw [hw m h, hqa, turn, turn]
      have P := hT m h
      refine ⟨hcs _ y, hcs _ y, ?_, ?_, ?_⟩
      · rw [hc]; simp only [hfa]; exact P.near y hy p hp
      · rw [hc]; exact cen_abs hF (hg _ (h3 m h)) P.tt.1 hy
      · rw [hc]; exact cen_abs hF (hg _ (hib m h).1) P.tt.2 hy) i
  unfold dN
  rw [key, sum_image fi, sum_image qi]
  congr 1
  · congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [arcStr_dg, hu j (mem_range.1 hj), hfa, hc]; rfl
  · refine sum_congr rfl fun m h => ?_
    have e : w (f (m / 3), f (ib m)) = m := by rw [← hqa, hw m h]
    simp only [e, hqa, st_turn]
    rw [hfa, hfa, hc]
    unfold LS gs' ge' gzs gze zs ze; rfl
end
end SigmaFifteen.Num.Rg
