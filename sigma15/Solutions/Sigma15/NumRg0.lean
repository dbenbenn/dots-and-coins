import Solutions.Sigma15.NumRg2
/-!
# The integer checker: digits of `N` for a random point
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num.Rg
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs Disks

/-- two arcs that do not reach each other around the turn meet in one interval -/
theorem mem_lens_iff' {β₁ β₂ φ₁ φ₂ : ℝ} (hφ : |φ₁ - φ₂| + β₁ + β₂ < 2 * Real.pi) (α : ℝ) :
    ((∃ m : ℤ, |α + m * (2 * Real.pi) - φ₁| ≤ β₁) ∧ ∃ m : ℤ, |α + m * (2 * Real.pi) - φ₂| ≤ β₂) ↔
      ∃ m : ℤ, max (φ₁ - β₁) (φ₂ - β₂) ≤ α + m * (2 * Real.pi) ∧ α + m * (2 * Real.pi) ≤ min (φ₁ + β₁) (φ₂ + β₂) := by
  constructor
  · rintro ⟨⟨m, hm⟩, n, hn⟩
    have hp := Real.pi_pos
    have e : m = n := by
      have h1 := neg_abs_le (φ₁ - φ₂); have h2 := le_abs_self (φ₁ - φ₂)
      rw [abs_le] at hm hn
      have h3 : ((m - n : ℤ) : ℝ) < 1 := by
        push_cast; by_contra h; nlinarith
      have h4 : (-1 : ℝ) < ((m - n : ℤ) : ℝ) := by
        push_cast; by_contra h; nlinarith
      have h5 : m - n < 1 := by exact_mod_cast h3
      have h6 : -1 < m - n := by exact_mod_cast h4
      omega
    subst e
    rw [abs_le] at hm hn
    exact ⟨m, max_le (by linarith) (by linarith), le_min (by linarith) (by linarith)⟩
  · rintro ⟨m, h, h'⟩
    rw [max_le_iff] at h
    rw [le_min_iff] at h'
    exact ⟨⟨m, abs_le.2 ⟨by linarith, by linarith⟩⟩, m, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- Two arcs meet in the lens, except for its end. -/
theorem lens_ae' {n : ℕ} (hn : 0 < n) {σ R R' r φ φ' : ℝ} (hφ : |φ - φ'| + hw σ R r + hw σ R' r < 2 * Real.pi) :
    ∀ᵐ t : ℝ, (arcInd n (st n σ R φ r) (en n σ R φ r) (n * t) = 1 ∧ arcInd n (st n σ R' φ' r) (en n σ R' φ' r) (n * t) = 1 ↔
      arcInd n (max (st n σ R φ r) (st n σ R' φ' r))
        (max (max (st n σ R φ r) (st n σ R' φ' r)) (min (en n σ R φ r) (en n σ R' φ' r))) (n * t) = 1) := by
  filter_upwards [ae_ne hn (max (st n σ R φ r) (st n σ R' φ' r))] with t ht
  have h1 : arcInd n (st n σ R φ r) (en n σ R φ r) (n * t) = 1 ↔ _ := arc_cell hn φ (hw σ R r) t
  have h2 : arcInd n (st n σ R' φ' r) (en n σ R' φ' r) (n * t) = 1 ↔ _ := arc_cell hn φ' (hw σ R' r) t
  rw [h1, h2, mem_lens_iff' hφ, arcInd_eq_one]
  refine exists_congr fun m => ?_
  have e1 : max (φ - hw σ R r) (φ' - hw σ R' r) ≤ 2 * Real.pi * t + m * (2 * Real.pi) ↔ max (st n σ R φ r) (st n σ R' φ' r) ≤ n * t + m * n := by
    rw [max_le_iff, max_le_iff, st, st, cell_le hn, cell_le hn]
  have e2 : 2 * Real.pi * t + m * (2 * Real.pi) ≤ min (φ + hw σ R r) (φ' + hw σ R' r) ↔ n * t + m * n ≤ min (en n σ R φ r) (en n σ R' φ' r) := by
    rw [le_min_iff, le_min_iff, en, en, le_cell hn, le_cell hn]
  rw [e1, e2]
  refine and_congr_right fun h => ⟨fun h' => le_max_of_le_right h', fun h' => ?_⟩
  exact (le_max_iff.1 h').resolve_left fun h'' => ht m (le_antisymm h'' h)

/-- **Digits of `N`**: disks and lenses. `P` lists the pairs of neighboring disks once; `Ψ q`, `Ψ' q` are polar angles of the two centers of the pair `q`
such that the arcs do not reach each other around the turn. -/
theorem dig_fN' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {E : Ω → PQ} {R : Set PQ} (hR : Pts μ E R) {n M : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) (F : Finset (ℤ × ℤ))
    (hF : ∀ y ∈ R, ∀ α, ∀ a, nsq (circ r α + latPt a.1 a.2 - y) ≤ nsq y → a ∈ F) (Φ : ℤ × ℤ → PQ → ℝ)
    (hΦm : ∀ a ∈ F, Measurable (Φ a)) (hΦ : ∀ a ∈ F, ∀ y ∈ R, y - latPt a.1 a.2 = circ (Rn a y) (Φ a y))
    (hΦM : ∀ a ∈ F, ∀ y ∈ R, |Φ a y| ≤ 2 * Real.pi * (M - 1) - Real.pi / 2)
    (P : Finset ((ℤ × ℤ) × (ℤ × ℤ))) (hPF : ∀ q ∈ P, q.1 ∈ F ∧ q.2 ∈ F ∧ q.1 ≠ q.2 ∧ (q.2, q.1) ∉ P)
    (hP : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → nsq (latPt a.1 a.2 - latPt b.1 b.2) < 16 / 3 → (a, b) ∈ P ∨ (b, a) ∈ P)
    (Ψ Ψ' : (ℤ × ℤ) × (ℤ × ℤ) → PQ → ℝ) (hΨm : ∀ q ∈ P, Measurable (Ψ q) ∧ Measurable (Ψ' q))
    (hΨ : ∀ q ∈ P, ∀ y ∈ R, y - latPt q.1.1 q.1.2 = circ (Rn q.1 y) (Ψ q y) ∧ y - latPt q.2.1 q.2.2 = circ (Rn q.2 y) (Ψ' q y) ∧
      |Ψ q y - Ψ' q y| + hw (nsq y) (Rn q.1 y) r + hw (nsq y) (Rn q.2 y) r < 2 * Real.pi ∧ |Ψ q y| ≤ 2 * Real.pi * (M - 1) - Real.pi / 2 ∧ |Ψ' q y| ≤ 2 * Real.pi * (M - 1) - Real.pi / 2) (i : ℤ) :
    dig μ n (fun t ω => fN (circ r (2 * Real.pi * t)) (E ω)) i =
      1 - ∑ a ∈ F, arcStr μ n M (fun ω => st n (nsq (E ω)) (Rn a (E ω)) (Φ a (E ω)) r) (fun ω => en n (nsq (E ω)) (Rn a (E ω)) (Φ a (E ω)) r) i +
        ∑ q ∈ P, arcStr μ n M
          (fun ω => lst (fun y => st n (nsq y) (Rn q.1 y) (Ψ q y) r) (fun y => st n (nsq y) (Rn q.2 y) (Ψ' q y) r) (E ω))
          (fun ω => len (fun y => st n (nsq y) (Rn q.1 y) (Ψ q y) r) (fun y => en n (nsq y) (Rn q.1 y) (Ψ q y) r)
            (fun y => st n (nsq y) (Rn q.2 y) (Ψ' q y) r) (fun y => en n (nsq y) (Rn q.2 y) (Ψ' q y) r) (E ω)) i := by
  classical
  have hmem := hR.mem
  have bmE : ∀ {f : ℝ → PQ → ℝ}, BM f → BM fun t ω => f t (E ω) := fun hf =>
    ⟨hf.meas.comp (measurable_fst.prodMk (hR.meas.comp measurable_snd)), let ⟨C, h⟩ := hf.bd; ⟨C, fun t ω => h t _⟩⟩
  have hsq : ∀ a, ∀ y ∈ R, nsq y ≤ Rn a y ^ 2 := fun a y hy => by
    rw [Rn, Real.sq_sqrt (PartA1.nsq_nonneg _)]
    exact center_far (hR.hex hy) a
  have hpos : ∀ a, ∀ y ∈ R, 0 < Rn a y := fun a y hy =>
    Real.sqrt_pos.2 (zero_lt_one.trans_le ((hR.lo y hy).trans (center_far (hR.hex hy) a)))
  have hms := fun a (ha : a ∈ F) => measurable_st n r PartA2.measurable_nsq (measurable_Rn a) (hΦm a ha)
  have hb := fun a (ha : a ∈ F) => bm_arc n (hms a ha).1 (hms a ha).2
  have hrng := fun a (ha : a ∈ F) y (hy : y ∈ R) => ends_range (n := n) hr (hpos a y hy) (hsq a y hy) (hΦM a ha y hy)
  have hm1 := fun q (hq : q ∈ P) => measurable_st n r PartA2.measurable_nsq (measurable_Rn q.1) (hΨm q hq).1
  have hm2 := fun q (hq : q ∈ P) => measurable_st n r PartA2.measurable_nsq (measurable_Rn q.2) (hΨm q hq).2
  have hms' := fun q (hq : q ∈ P) => (hm1 q hq).1.max (hm2 q hq).1
  have hme' := fun q (hq : q ∈ P) => (hms' q hq).max ((hm1 q hq).2.min (hm2 q hq).2)
  have hb' := fun q (hq : q ∈ P) => bm_arc n (hms' q hq) (hme' q hq)
  have hr1 := fun q (hq : q ∈ P) y (hy : y ∈ R) => ends_range (n := n) hr (hpos q.1 y hy) (hsq q.1 y hy) (hΨ q hq y hy).2.2.2.1
  have hr2 := fun q (hq : q ∈ P) y (hy : y ∈ R) => ends_range (n := n) hr (hpos q.2 y hy) (hsq q.2 y hy) (hΨ q hq y hy).2.2.2.2
  rw [dig_congr _ (bmE (bm_good good_fN r)) (((bm_const 1).sub (BM.sum F fun a ha => bmE (hb a ha))).add (BM.sum P fun q hq => bmE (hb' q hq))) hn,
    dig_add _ ((bm_const 1).sub (BM.sum F fun a ha => bmE (hb a ha))) (BM.sum P fun q hq => bmE (hb' q hq)), dig_sub _ (bm_const 1) (BM.sum F fun a ha => bmE (hb a ha)),
    dig_one, dig_sum _ F fun a ha => bmE (hb a ha), dig_sum _ P fun q hq => bmE (hb' q hq)]
  · congr 1
    · congr 1
      refine Finset.sum_congr rfl fun a ha => ?_
      exact dig_arc _ hn ((hms a ha).1.comp hR.meas) ((hms a ha).2.comp hR.meas) (hmem.mono fun ω hy => (hrng a ha _ hy).1) (hmem.mono fun ω hy => (hrng a ha _ hy).2.1)
        (hmem.mono fun ω hy => (hrng a ha _ hy).2.2.1) (hmem.mono fun ω hy => (hrng a ha _ hy).2.2.2) i
    · refine Finset.sum_congr rfl fun q hq => ?_
      have hs : ∀ y ∈ R, |max (st n (nsq y) (Rn q.1 y) (Ψ q y) r) (st n (nsq y) (Rn q.2 y) (Ψ' q y) r)| + n ≤ M * n := fun y hy => by
        rcases max_choice (st n (nsq y) (Rn q.1 y) (Ψ q y) r) (st n (nsq y) (Rn q.2 y) (Ψ' q y) r) with h | h <;> rw [h]
        · exact (hr1 q hq y hy).2.2.1
        · exact (hr2 q hq y hy).2.2.1
      refine dig_arc _ hn ((hms' q hq).comp hR.meas) ((hme' q hq).comp hR.meas) (Filter.Eventually.of_forall fun y => le_max_left _ _) (hmem.mono fun ω hy => ?_)
        (hmem.mono fun ω hy => hs _ hy) (hmem.mono fun ω hy => ?_) i
      all_goals (dsimp only [Function.comp]; generalize E ω = y at hy ⊢)
      · refine max_le (le_add_of_nonneg_right (Nat.cast_nonneg n)) ((min_le_left _ _).trans ((hr1 q hq y hy).2.1.trans ?_))
        exact add_le_add_left (le_max_left _ _) _
      · rcases max_choice (max (st n (nsq y) (Rn q.1 y) (Ψ q y) r) (st n (nsq y) (Rn q.2 y) (Ψ' q y) r))
          (min (en n (nsq y) (Rn q.1 y) (Ψ q y) r) (en n (nsq y) (Rn q.2 y) (Ψ' q y) r)) with h | h <;> rw [h]
        · exact hs y hy
        · rcases min_choice (en n (nsq y) (Rn q.1 y) (Ψ q y) r) (en n (nsq y) (Rn q.2 y) (Ψ' q y) r) with h | h <;> rw [h]
          · exact (hr1 q hq y hy).2.2.2
          · exact (hr2 q hq y hy).2.2.2
  · filter_upwards [hmem] with ω hy
    generalize E ω = y at hy ⊢
    have h1 := (Finset.eventually_all F).2 fun a (_ : a ∈ F) => (disk_arc hn (φ := Φ a y) hr (hpos a y hy) (hsq a y hy)).1
    have h2 := (Finset.eventually_all P).2 fun q (_ : q ∈ P) => (disk_arc hn (φ := Ψ q y) hr (hpos q.1 y hy) (hsq q.1 y hy)).1
    have h3 := (Finset.eventually_all P).2 fun q (_ : q ∈ P) => (disk_arc hn (φ := Ψ' q y) hr (hpos q.2 y hy) (hsq q.2 y hy)).1
    have h4 := (Finset.eventually_all P).2 fun q (hq : q ∈ P) =>
      lens_ae' hn (hΨ q hq y hy).2.2.1
    filter_upwards [h1, h2, h3, h4] with t h1 h2 h3 h4
    have e : ∀ (a : ℤ × ℤ) (c : PQ), y - latPt a.1 a.2 = c →
        circ r (2 * Real.pi * t) + latPt a.1 a.2 - y = circ r (2 * Real.pi * t) - c := fun a c h => by rw [← h]; abel
    rw [fN_eq (hR.hi y hy) F (hF y hy _), half_sum F P (fun a b => Disks.dN (circ r (2 * Real.pi * t)) y a * Disks.dN (circ r (2 * Real.pi * t)) y b)
      (fun a b => mul_comm _ _) hPF]
    · congr 1
      · congr 1
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [arcInd_eq, Disks.dN, e a _ (hΦ a ha y hy)]
        simp only [h1 a ha]
      · refine Finset.sum_congr rfl fun q hq => ?_
        rw [arcInd_eq, Disks.dN, Disks.dN, e _ _ (hΨ q hq y hy).1, e _ _ (hΨ q hq y hy).2.1]
        simp only [← h4 q hq, h2 q hq, h3 q hq, ite_and, ite_mul, one_mul, zero_mul]
    · intro a ha b hb hab h h'
      have h16 : 16 / 3 ≤ nsq (latPt a.1 a.2 - latPt b.1 b.2) := by
        by_contra hlt
        rcases hP a ha b hb hab (not_le.1 hlt) with h'' | h''
        · exact h h''
        · exact h' h''
      by_contra hne
      have ha1 : nsq (circ r (2 * Real.pi * t) + latPt a.1 a.2 - y) ≤ nsq y := by
        by_contra hh; exact hne (by simp [Disks.dN, hh])
      have hb1 : nsq (circ r (2 * Real.pi * t) + latPt b.1 b.2 - y) ≤ nsq y := by
        by_contra hh; exact hne (by simp [Disks.dN, hh])
      have hy43 := hR.hi y hy
      generalize nsq y = s at *
      generalize circ r (2 * Real.pi * t) = x at *
      generalize latPt a.1 a.2 = u at *
      generalize latPt b.1 b.2 = v at *
      simp only [nsq, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at *
      nlinarith [sq_nonneg ((x.1 + u.1 - y.1) + (x.1 + v.1 - y.1)), sq_nonneg ((x.2 + u.2 - y.2) + (x.2 + v.2 - y.2))]
end SigmaFifteen.Num.Rg
