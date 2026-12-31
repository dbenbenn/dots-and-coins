import Solutions.Sigma15.SxRg7
/-!
# Up to 16384 tiles: digits of `N` from the records, and the flags
Copy of `NumRg10.lean` for the unit and the accumulators of `SxDef.lean`, made by `native/pairs/clone`.
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.NF.Rg
open SigmaFifteen.Num hiding sq
open SigmaFifteen.Num.Rg SigmaFifteen.NF
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs
attribute [local irreducible] TU STEP

/-! ### Flags: the ends left out in the first pass are those of the canceling pairs -/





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
theorem dN_records (hR : Pts μ E Y) (hF : F.OK) (hC : C.OK) {J : Finset ℕ} {D ib : ℕ → ℕ} {T : ℕ → ℕ × ℕ} (hg : ∀ j ∈ J, GR F C Y (D j)) (hm : ∀ j ∈ J, ∀ j' ∈ J, gi (D j) = gi (D j') → j = j')
    (hbd : ∀ j ∈ J, annIn C (gi (D j)) = true)
    {PK : Finset ℕ} (hPK : ∀ m, m ∈ PK ↔ m / 3 ∈ J ∧ ∃ j ∈ J, gi (D j) = nb (m % 3) (gi (D (m / 3)))) (hib : ∀ m ∈ PK, ib m ∈ J ∧ gi (D (ib m)) = nb (m % 3) (gi (D (m / 3))))
    (hT : ∀ m ∈ PK, PairF C Y (D (m / 3)) (D (ib m)) (T m).1 (T m).2) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hcov : ∀ y ∈ Y, ∀ α, ∀ l : ℤ × ℤ, nsq (circ (C.rr p) α + latPt l.1 l.2 - y) ≤ nsq y → ∃ j ∈ J, ptI (gi (D j)) = l) (i : ℤ) :
    dN μ F.n E (C.rr p) i = 1 - ∑ j ∈ J, (dE F C μ E (D j) p i - dB F C μ E (D j) p i) + ∑ m ∈ PK, LS F C μ E (D (m / 3)) (D (ib m)) (T m).1 (T m).2 p i := by
  classical
  have hn : 0 < F.n := by have := hF.n64; omega
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℤ × ℤ, f = fun j => ptI (gi (D j)) := ⟨_, rfl⟩
  have hfa : ∀ j, f j = ptI (gi (D j)) := fun j => by rw [hf]
  have fi : Set.InjOn f (J) := by
    intro j hj j' hj' h
    rw [hfa, hfa] at h
    exact hm j hj j' hj' (ptI_inj h)
  obtain ⟨q, hq⟩ : ∃ q : ℕ → (ℤ × ℤ) × (ℤ × ℤ), q = fun m => (f (m / 3), f (ib m)) := ⟨_, rfl⟩
  have hqa : ∀ m, q m = (f (m / 3), f (ib m)) := fun m => by rw [hq]
  have h3 : ∀ m ∈ PK, m / 3 ∈ J := fun m h => ((hPK m).1 h).1
  have qd : ∀ m ∈ PK, f (ib m) = ((f (m / 3)).1 + (Num.Rg.dir (m % 3)).1, (f (m / 3)).2 + (Num.Rg.dir (m % 3)).2) := fun m h => by
    rw [hfa, hfa, (hib m h).2, ptI_nb (ann_bd hC (hbd _ (h3 m h))) (Nat.mod_lt _ (by norm_num))]
  have qi : Set.InjOn q PK := by
    intro m h m' h' e
    rw [hqa, hqa, Prod.mk.injEq] at e
    have e1 := fi (by simpa using h3 m h) (by simpa using h3 m' h') e.1
    have e2 := e.2
    rw [qd m h, qd m' h', e1, Prod.mk.injEq] at e2
    have e3 := dir_inj (Nat.mod_lt m (by norm_num)) (Nat.mod_lt m' (by norm_num)) (Prod.ext (by linarith [e2.1]) (by linarith [e2.2]))
    omega
  obtain ⟨u, hu⟩ : ∃ u : ℤ × ℤ → ℕ, ∀ j ∈ J, u (f j) = j := ⟨Function.invFunOn f (J), fun j hj => fi.leftInvOn_invFunOn (by simpa using hj)⟩
  obtain ⟨w, hw⟩ : ∃ w : (ℤ × ℤ) × (ℤ × ℤ) → ℕ, ∀ m ∈ PK, w (q m) = m := ⟨Function.invFunOn q PK, fun m hm => qi.leftInvOn_invFunOn hm⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ → PQ → ℝ, c = fun g => cen (gi g) (gsl g) (geh g) := ⟨_, rfl⟩
  have hcm : ∀ g, Measurable (c g) := fun g => by rw [hc]; exact measurable_cen _ _ _
  have hcs : ∀ j y, y - latPt (f j).1 (f j).2 = circ (Rn (f j) y) (c (D j) y) := fun j y => by rw [hfa, hc]; exact cen_spec _ _ _ _
  have turn : ∀ (R φ : ℝ) (t : ℕ), circ R (φ + 2 * Real.pi * t) = circ R φ := fun R φ t => by
    unfold circ
    rw [show φ + 2 * Real.pi * t = φ + (t : ℕ) * (2 * Real.pi) by ring, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  have key := dig_fN' (M := MW) hR hn (hC.rrr_mem hp).2.2 ((J).image f) (fun y hy α l h => by
      obtain ⟨j, hj, e⟩ := hcov y hy α l h
      exact mem_image.2 ⟨j, hj, by rw [hfa]; exact e⟩)
    (fun l => c (D (u l))) (fun l _ => hcm _) (fun l hl y _ => by
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hl
      rw [hu j (hj)]; exact hcs j y)
    (fun l hl y hy => by
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hl
      have := cen_abs hF (hg j (hj)) (Nat.zero_le 1) hy
      rw [hu j (hj), hc]; simpa using this)
    (PK.image q) (fun r hr => by
      obtain ⟨m, h, rfl⟩ := mem_image.1 hr
      rw [hqa]
      refine ⟨mem_image.2 ⟨_, (h3 m h), rfl⟩, mem_image.2 ⟨_, (hib m h).1, rfl⟩, fun e => ?_, fun h' => ?_⟩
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
      have mk : ∀ j ∈ J, ∀ j' ∈ J, ∀ d < 3, f j' = ((f j).1 + (Num.Rg.dir d).1, (f j).2 + (Num.Rg.dir d).2) → (f j, f j') ∈ PK.image q := by
        intro j hj j' hj' d hd e
        have a1 : (3 * j + d) / 3 = j := by omega
        have a2 : (3 * j + d) % 3 = d := by omega
        have e' : gi (D j') = nb d (gi (D j)) := ptI_inj (by rw [ptI_nb (ann_bd hC (hbd _ hj)) hd, ← hfa, ← hfa, e])
        have hM : 3 * j + d ∈ PK := (hPK _).2 ⟨by rw [a1]; exact hj, j', hj', by rw [a1, a2]; exact e'⟩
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
    rw [arcStr_dg, hu j (hj), hfa, hc]; rfl
  · refine sum_congr rfl fun m h => ?_
    have e : w (f (m / 3), f (ib m)) = m := by rw [← hqa, hw m h]
    simp only [e, hqa, st_turn]
    rw [hfa, hfa, hc]
    unfold LS gs' ge' gzs gze zs ze; rfl
end
end SigmaFifteen.NF.Rg
