import Solutions.Sigma15.NumRg5
import Solutions.Sigma15.NumU
/-!
# The integer checker, better units: disks of which only ranges are kept, the mark of regular disks
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num.Rg
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs
attribute [local irreducible] STEP TU H0 h0 PM endK noarc outside inside sideOK endP uend ucrude
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {E : Ω → PQ} {S : Set (PQ × ℝ × ℝ)} {φ : Ω → ℝ × ℝ}
variable {tab : ℕ} {b : Box} {C : Cell} {F : Fmt} {Y : Set PQ}

/-- start and end of an arc in ranges -/
def InR (F : Fmt) (C : Cell) (Y : Set PQ) (i sl sh el eh : ℕ) : Prop :=
  ∀ y ∈ Y, ∀ p ∈ Set.Icc (0 : ℝ) 1, (sl : ℝ) / F.T ≤ zs F C i sl eh p y ∧ zs F C i sl eh p y ≤ (sh : ℝ) / F.T ∧ (el : ℝ) / F.T ≤ ze F C i sl eh p y ∧ ze F C i sl eh p y ≤ (eh : ℝ) / F.T ∧
    zs F C i sl eh p y ≤ ze F C i sl eh p y
/-- the deposit of an arc -/
def Dep (F : Fmt) (C : Cell) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (E : Ω → PQ) (i sl eh : ℕ) (A A' : Acc) : Prop :=
  ∀ N a, Good F N A a → Good F (N + 2 * (F.n + 2)) A' fun p j => a p j + sgn false * (dg μ F.n (fun ω => ze F C i sl eh p (E ω)) j - dg μ F.n (fun ω => zs F C i sl eh p (E ω)) j)

omit [IsProbabilityMeasure μ] in
theorem dsing_step {k h sl sh el eh : ℕ} {ok : Bool} {dep : Acc → Acc} {s : DS} (h1 : (dsing k h sl sh el eh ok dep s).ok = true)
    (H : ok = true → eh < 17592186044416 → eh < sl + TU → (sl ≤ sh ∧ el ≤ eh ∧ sh ≤ eh ∧ sl ≤ el ∧ sl < eh) ∧
      (annIn C (rf h 0 14) = true → InR F C Y (rf h 0 14) sl sh el eh ∧ Dep F C μ E (rf h 0 14) sl eh s.A (dep s.A))) :
    ∃ g, gi g = rf h 0 14 ∧ g < 2 ^ 223 ∧ StepOK F C μ E Y k g s (dsing k h sl sh el eh ok dep s) := by
  unfold dsing at h1 ⊢; beta_reduce at h1 ⊢
  have i0 := rf_lt h 0 14; have f0 := rf_lt h 16 3; have f1 := rf_lt h 19 3; have q0 := rf_lt h 22 27
  generalize rf h 0 14 = idx at *
  generalize rf h 16 3 = fE at *
  generalize rf h 19 3 = fS at *
  generalize rf h 22 27 = q at *
  simp only [Bool.and_eq_true, blt_iff, beq_iff, mul', add'] at h1
  obtain ⟨⟨⟨⟨⟨o, o1⟩, lt⟩, fl⟩, c1⟩, c2⟩ := h1
  have fl : fE = 0 ↔ fS = 0 := by
    rw [beq_dec, beq_dec] at fl
    by_cases a : fE = 0 <;> by_cases b : fS = 0 <;> simp [a, b] at fl ⊢
  obtain ⟨⟨b1, b2, b3, b4, b5⟩, H⟩ := H o1 c1 (by omega)
  obtain ⟨g, eg⟩ : ∃ g, g = rgp sl sh el eh (idx + (fE + fS * 2 ^ 3) * 2 ^ 14 + q * 2 ^ 20) := exists_eq
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ := rgp_dec (by omega) (by omega) (by omega) (by omega) i0 f0 f1 q0 eg
  have bd := rgp_223 (by omega) (by omega) (by omega) (by omega) i0 f0 f1 q0 eg
  refine ⟨g, d5, bd, ⟨o, by rw [d5]; exact lt, d0, d5.symm, by simp only [add', shl', one_mul, d5], by simp only [add', shl', mul', eg], ?_, ?_, fun ha => ?_⟩⟩
  · simp only [add', beq_dec, d6, Bool.cond_decide]
  · simp only [add', beq_dec, d7, Bool.cond_decide]
  rw [d5] at ha
  obtain ⟨H1, H2⟩ := H ha
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, fun y hy p hp => ?_⟩, fun N a hN => ?_⟩
  · unfold gzs gze; rw [d1, d2, d3, d4, d5]; exact H1 y hy p hp
  · have G := cond_good (f := fE) (H2 N a hN) (hN.mono (Nat.le_add_right N (2 * (F.n + 2))))
    have e : (fun p i => a p i + DD F C μ E g p i) = fun p i => a p i + if fE = 0 then sgn false * (dg μ F.n (fun ω => ze F C idx sl eh p (E ω)) i - dg μ F.n (fun ω => zs F C idx sl eh p (E ω)) i) else 0 := by
      funext p i
      unfold DD dE dB gzs gze
      rw [d1, d4, d5, d6, d7]
      by_cases a : fE = 0
      · rw [if_pos a, if_pos a, if_pos (fl.1 a)]; simp only [sgn]; simp; ring
      · rw [if_neg a, if_neg a, if_neg (fun h => a (fl.2 h)), add_zero]
    rw [e]; exact G

/-- deposit from ranges -/
theorem dep_crude (hR : Pts μ E Y) (hF : F.OK) {i sl sh el eh : ℕ} (H : InR F C Y i sl sh el eh) (b1 : sl ≤ sh) (b2 : el ≤ eh) (b3 : sl < eh) (c1 : eh < 17592186044416) (c2 : eh < sl + TU) (A : Acc) :
    Dep F C μ E i sl eh A (ucrude F false sl sh el eh A) := fun N a hN => by
  have T0 := hF.rT_pos
  have tu : (17592186044416 : ℕ) ≤ 4 * TU := by norm_num [TU, NA, STEP]
  refine (hN.ucrude hF (μ := μ) false b1 b2 b3 (by omega) (by omega) (s := fun p ω => zs F C i sl eh p (E ω)) (e := fun p ω => ze F C i sl eh p (E ω))
    (fun p => (measurable_zs _ _ _ _ _ _).comp hR.meas) (fun p => (measurable_ze _ _ _ _ _ _).comp hR.meas) fun p hp => hR.mem.mono fun ω hy => ?_).mono (by omega)
  obtain ⟨r1, r2, r3, r4, r5⟩ := H _ hy p hp
  refine ⟨le_trans (div_nonneg (Nat.cast_nonneg _) T0.le) r1, r4.trans ?_, r5, Or.inr ⟨r1, r2, r3, r4⟩⟩
  rw [div_le_iff₀ T0, mul_assoc, mul_comm (F.n : ℝ), hF.rTnR]
  exact_mod_cast (by omega : eh ≤ 4 * TU)

theorem dcru2_step (ht : TabOK tab) (hb : b.OKS S) (hL : Law μ S E φ) (hC : C.OK) (hF : F.OK) {k h : ℕ} {inn : Bool} {s : DS} (h1 : (dcru2 tab b C F k h inn s).ok = true) :
    ∃ g, gi g = rf h 0 14 ∧ g < 2 ^ 223 ∧ StepOK F C μ E (Yof S) k g s (dcru2 tab b C F k h inn s) := by
  have hR := pts hb hL
  unfold dcru2 at h1 ⊢; beta_reduce at h1 ⊢
  refine dsing_step h1 fun o1 c1 c2 => ?_
  clear h1
  have i0 := rf_lt h 0 14
  generalize rf h 0 14 = idx at *
  generalize rf h 49 13 = ol at *
  generalize rf h 62 13 = il at *
  generalize rf h 75 13 = ir at *
  generalize rf h 88 13 = or' at *
  simp only [Bool.and_eq_true, blt_iff, mul'] at o1 c1 c2 ⊢
  obtain ⟨⟨⟨⟨⟨⟨b1, -⟩, o1⟩, v1⟩, o2⟩, v2⟩, inn1⟩ := o1
  have sp : 0 < STEP := by norm_num [STEP]
  have L1 : ol * STEP < or' * STEP := Nat.mul_lt_mul_of_pos_right b1 sp
  have inn2 : inn = true → ol * STEP ≤ il * STEP ∧ il * STEP ≤ ir * STEP ∧ ir * STEP ≤ or' * STEP ∧ inside tab b C idx il = true ∧ inside tab b C idx ir = true := by
    intro hi
    simp only [hi, cond_true, Bool.and_eq_true, Nat.ble_eq] at inn1
    obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := inn1
    exact ⟨Nat.mul_le_mul_right _ a1, Nat.mul_le_mul_right _ a2, Nat.mul_le_mul_right _ a3, a4, a5⟩
  obtain ⟨sh, esh⟩ : ∃ sh, sh = cond inn (il * STEP) (or' * STEP) := ⟨_, rfl⟩
  obtain ⟨el, eel⟩ : ∃ el, el = cond inn (ir * STEP) (ol * STEP) := ⟨_, rfl⟩
  rw [← esh, ← eel]
  have B : ol * STEP ≤ sh ∧ sh ≤ or' * STEP ∧ ol * STEP ≤ el ∧ el ≤ or' * STEP := by
    cases inn
    · simp only [cond_false] at esh eel; omega
    · simp only [cond_true] at esh eel; have := inn2 rfl; omega
  obtain ⟨B1, B2, B3, B4⟩ := B
  refine ⟨⟨B1, B4, B2, B3, L1⟩, fun ha => ?_⟩
  have gr : InR F C (Yof S) idx (ol * STEP) sh el (or' * STEP) := by
    intro y hy p hp
    obtain ⟨u, v, hS⟩ := id hy
    have w1 := outside_sound' ht hb hC i0 ha o1 hS hp
    have w2 := outside_sound' ht hb hC i0 ha o2 hS hp
    have w3 := (side_sound' ht hb hC i0 ha (by norm_num) v1 hS).2 rfl
    have w4 := (side_sound' ht hb hC i0 ha (by norm_num) v2 hS).1 rfl
    rw [tang_rad] at w1 w2 w3 w4
    obtain ⟨e1, e2, e3, e4⟩ := ends_cru (i := idx) (sl := ol * STEP) (eh := or' * STEP) hF hC hp (hR.hex hy) (hR.lo y hy) L1.le c2 w3 w4 w1 w2
    refine ⟨e1, ?_, ?_, e3, e2⟩
    · cases hi : inn
      · simp only [hi, cond_false] at esh
        rw [esh]; exact e2.trans e3
      · have a := inn2 hi
        simp only [hi, cond_true] at esh
        have w5 := inside_sound' ht hb hC i0 ha a.2.2.2.1 hS hp
        rw [tang_rad] at w5
        rw [esh]; exact (e4 _ (by omega) (by omega) w5).1
    · cases hi : inn
      · simp only [hi, cond_false] at eel
        rw [eel]; exact e1.trans e2
      · have a := inn2 hi
        simp only [hi, cond_true] at eel
        have w5 := inside_sound' ht hb hC i0 ha a.2.2.2.2 hS hp
        rw [tang_rad] at w5
        rw [eel]; exact (e4 _ (by omega) (by omega) w5).2
  exact ⟨gr, dep_crude hR hF gr B1 B4 L1 c1 c2 _⟩

/-! ### The mark of a regular disk -/
theorem rf_mark {g k w : ℕ} (h : k + w ≤ 223) : rf (g + 2 ^ 223) k w = rf g k w := by
  obtain ⟨m, hm⟩ : ∃ m, 223 = k + (w + m) := ⟨223 - (k + w), by omega⟩
  have e : 2 ^ 223 = 2 ^ k * (2 ^ w * 2 ^ m) := by rw [hm, pow_add, pow_add]
  rw [e, rf_eq, rf_eq, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
theorem rf_mark0 {g : ℕ} (h : g < 2 ^ 223) : rf g 223 1 = 0 := by rw [rf_eq, Nat.div_eq_of_lt h, Nat.zero_mod]

/-- a marked record has two linear ends -/
def Mk (F : Fmt) (C : Cell) (S : Set (PQ × ℝ × ℝ)) (g h : ℕ) : Prop := annIn C (gi g) = true → rf g 223 1 = 1 → LR F C S g h

theorem dreg2_step (ht : TabOK tab) (hb : b.OKS S) (hL : Law μ S E φ) (hC : C.OK) (hF : F.OK) {k h : ℕ} {s : DS} (h1 : (dreg2 tab b C F k h s).ok = true) :
    ∃ g, gi g = rf h 0 14 ∧ Mk F C S g h ∧ StepOK F C μ E (Yof S) k g s (dreg2 tab b C F k h s) := by
  unfold dreg2 at h1 ⊢; beta_reduce at h1 ⊢
  obtain ⟨g, e, bd, L, T⟩ := dreg_step' ht hb hL hC hF h1
  generalize dreg tab b C F k h s = s' at *
  have e1 : gi (g + 2 ^ 223) = gi g := rf_mark (by norm_num)
  have e2 : gsl (g + 2 ^ 223) = gsl g := rf_mark (by norm_num)
  have e3 : gsh (g + 2 ^ 223) = gsh g := rf_mark (by norm_num)
  have e4 : gel (g + 2 ^ 223) = gel g := rf_mark (by norm_num)
  have e5 : geh (g + 2 ^ 223) = geh g := rf_mark (by norm_num)
  have e6 : gfE (g + 2 ^ 223) = gfE g := rf_mark (by norm_num)
  have e7 : gfS (g + 2 ^ 223) = gfS g := rf_mark (by norm_num)
  have e8 : gzs F C (g + 2 ^ 223) = gzs F C g := by unfold gzs; rw [e1, e2, e5]
  have e9 : gze F C (g + 2 ^ 223) = gze F C g := by unfold gze; rw [e1, e2, e5]
  have bd' : g + 2 ^ 223 < 2 ^ 224 := by rw [show (2 : ℕ) ^ 224 = 2 ^ 223 + 2 ^ 223 by norm_num]; exact Nat.add_lt_add_right bd _
  refine ⟨g + 2 ^ 223, e1.trans e, fun ha _ => ?_, ⟨T.ok, by rw [e1]; exact T.lt, bd', by rw [e1]; exact T.prev, by rw [e1]; exact T.X, ?_, by rw [e6]; exact T.nE, by rw [e7]; exact T.nS, fun ha => ?_⟩⟩
  · rw [e1] at ha
    have := L ha
    unfold LR at this ⊢
    rw [e2, e3, e4, e5, e8, e9]; exact this
  · change s'.RG +' 1 <<' (224 *' k +' 223) = _
    rw [T.RG]; simp only [add', shl', mul', one_mul]; rw [add_mul, ← pow_add, add_assoc, add_comm 223]
  · rw [e1] at ha
    obtain ⟨G, D⟩ := T.geo ha
    refine ⟨⟨by rw [e2, e3]; exact G.hs, by rw [e4, e5]; exact G.he, by rw [e3, e5]; exact G.sh, by rw [e2, e4]; exact G.sl, by rw [e2, e5]; exact G.lt, by rw [e2, e5]; exact G.turn,
      by rw [e2, e3, e4, e5, e8, e9]; exact G.rng⟩, fun N a hN => ?_⟩
    have e : DD F C μ E (g + 2 ^ 223) = DD F C μ E g := by funext p i; unfold DD dE dB; rw [e6, e7, e8, e9]
    rw [e]; exact D N a hN
end SigmaFifteen.Num.Rg
