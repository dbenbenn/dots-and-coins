import Solutions.Sigma15.NumRg2
/-!
# The integer checker: one step of the first pass, crude disks
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num.Rg
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs
attribute [local irreducible] STEP TU H0 h0 PM endK noarc outside inside sideOK endP uend ucrude
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {E : Ω → PQ} {S : Set (PQ × ℝ × ℝ)} {φ : Ω → ℝ × ℝ}
variable {tab : ℕ} {b : Box} {C : Cell} {F : Fmt}

theorem dcru_step (ht : TabOK tab) (hb : b.OKS S) (hL : Law μ S E φ) (hC : C.OK) (hF : F.OK) {k h : ℕ} {inn : Bool} {s : DS} (h1 : (dcru tab b C F k h inn s).ok = true) :
    ∃ g, gi g = rf h 0 14 ∧ StepOK F C μ E (Yof S) k g s (dcru tab b C F k h inn s) := by
  have hR := pts hb hL
  unfold dcru at h1 ⊢; beta_reduce at h1 ⊢
  have i0 := rf_lt h 0 14; have q0 := rf_lt h 22 27
  generalize rf h 0 14 = idx at *
  generalize rf h 22 27 = q at *
  generalize rf h 49 13 = ol at *
  generalize rf h 62 13 = il at *
  generalize rf h 75 13 = ir at *
  generalize rf h 88 13 = or' at *
  simp only [Bool.and_eq_true, blt_iff, add', mul'] at h1
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ok, lt⟩, -⟩, c1⟩, c2⟩, c3⟩, o1⟩, v1⟩, o2⟩, v2⟩, inn1⟩ := h1
  have tuS : TU = NA * STEP := by unfold TU; rfl
  have sp : 0 < STEP := by norm_num [STEP]
  have L1 : ol * STEP < or' * STEP := Nat.mul_lt_mul_of_pos_right c1 sp
  have L2 : or' * STEP < ol * STEP + TU := by rw [tuS]; have := Nat.mul_lt_mul_of_pos_right c2 sp; linarith
  have inn2 : inn = true → ol * STEP ≤ il * STEP ∧ il * STEP ≤ ir * STEP ∧ ir * STEP ≤ or' * STEP ∧ inside tab b C idx il = true ∧ inside tab b C idx ir = true := by
    intro hi
    simp only [hi, cond_true, Bool.and_eq_true, Nat.ble_eq] at inn1
    obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := inn1
    exact ⟨Nat.mul_le_mul_right _ a1, Nat.mul_le_mul_right _ a2, Nat.mul_le_mul_right _ a3, a4, a5⟩
  simp only [mul'] at *
  obtain ⟨sh, esh⟩ : ∃ sh, sh = cond inn (il * STEP) (or' * STEP) := ⟨_, rfl⟩
  obtain ⟨el, eel⟩ : ∃ el, el = cond inn (ir * STEP) (ol * STEP) := ⟨_, rfl⟩
  rw [← esh, ← eel]
  have B : ol * STEP ≤ sh ∧ sh ≤ or' * STEP ∧ ol * STEP ≤ el ∧ el ≤ or' * STEP := by
    cases inn
    · simp only [cond_false] at esh eel; omega
    · simp only [cond_true] at esh eel; have := inn2 rfl; omega
  obtain ⟨b1, b2, b3, b4⟩ := B
  obtain ⟨g, eg⟩ : ∃ g, g = rgp (ol * STEP) sh el (or' * STEP) (idx + (0 + 0 * 2 ^ 3) * 2 ^ 14 + q * 2 ^ 20) := exists_eq
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ := rgp_dec (by omega) (by omega) (by omega) (by omega) i0 (by norm_num) (by norm_num) q0 eg
  refine ⟨g, d5, ⟨ok, by rw [d5]; exact lt, d0, d5.symm, by simp only [add', shl', one_mul, d5], by simp only [add', shl', eg, zero_mul, add_zero], ?_, ?_, fun ha => ?_⟩⟩
  · simp only [d6, if_true, add_zero]
  · simp only [d7, if_true, add_zero]
  rw [d5] at ha
  have half : geh g < gsl g + TU := by rw [d4, d1]; omega
  have T0 := hF.rT_pos
  have gr : GR F C (Yof S) g := by
    refine ⟨by omega, by omega, by omega, by omega, by omega, half, fun y hy p hp => ?_⟩
    obtain ⟨u, v, hS⟩ := id hy
    have w1 := outside_sound' ht hb hC i0 ha o1 hS hp
    have w2 := outside_sound' ht hb hC i0 ha o2 hS hp
    have w3 := (side_sound' ht hb hC i0 ha (by norm_num) v1 hS).2 rfl
    have w4 := (side_sound' ht hb hC i0 ha (by norm_num) v2 hS).1 rfl
    rw [tang_rad] at w1 w2 w3 w4
    have E := ends_cru (i := gi g) (sl := gsl g) (eh := geh g) hF hC hp (hR.hex hy) (hR.lo y hy) (by omega) half
      (by rw [d1, d5]; exact w3) (by rw [d4, d5]; exact w4) (by rw [d1, d5]; exact w1) (by rw [d4, d5]; exact w2)
    obtain ⟨e1, e2, e3, e4⟩ := E
    unfold gzs gze
    refine ⟨e1, ?_, ?_, e3, e2⟩
    · cases hi : inn
      · simp only [hi, cond_false] at esh
        rw [d2, esh, ← d4]; exact e2.trans e3
      · have a := inn2 hi
        simp only [hi, cond_true] at esh
        have w5 := inside_sound' ht hb hC i0 ha a.2.2.2.1 hS hp
        rw [tang_rad] at w5
        rw [d2, esh]; exact (e4 _ (by omega) (by omega) (by rw [d5]; exact w5)).1
    · cases hi : inn
      · simp only [hi, cond_false] at eel
        rw [d3, eel, ← d1]; exact e1.trans e2
      · have a := inn2 hi
        simp only [hi, cond_true] at eel
        have w5 := inside_sound' ht hb hC i0 ha a.2.2.2.2 hS hp
        rw [tang_rad] at w5
        rw [d3, eel]; exact (e4 _ (by omega) (by omega) (by rw [d5]; exact w5)).2
  refine ⟨gr, fun N a hN => ?_⟩
  have tu : (17592186044416 : ℕ) ≤ 4 * TU := by norm_num [TU, NA, STEP]
  have G1 := (hN.ucrude hF (μ := μ) false (sl := ol * STEP) (sh := sh) (el := el) (eh := or' * STEP) b1 b4 L1 (by omega) (by omega) (s := fun p ω => gzs F C g p (E ω)) (e := fun p ω => gze F C g p (E ω))
    (fun p => (measurable_zs _ _ _ _ _ _).comp hL.meas) (fun p => (measurable_ze _ _ _ _ _ _).comp hL.meas) fun p hp => hR.mem.mono fun ω hy => by
      have r := gr.rng _ hy p hp
      rw [d1, d2, d3, d4] at r
      obtain ⟨r1, r2, r3, r4, r5⟩ := r
      refine ⟨le_trans (div_nonneg (Nat.cast_nonneg _) T0.le) r1, r4.trans ?_, r5, Or.inr ⟨r1, r2, r3, r4⟩⟩
      rw [div_le_iff₀ T0, mul_assoc, mul_comm (F.n : ℝ), hF.rTnR]
      exact_mod_cast (by omega : or' * STEP ≤ 4 * TU)).mono (N' := N + 2 * (F.n + 2)) (by omega)
  convert G1 using 4
  simp only [DD, dE, dB, d6, d7, if_true, sgn]; simp; ring

end SigmaFifteen.Num.Rg
