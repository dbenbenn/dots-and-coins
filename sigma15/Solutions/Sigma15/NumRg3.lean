import Solutions.Sigma15.NumRg2
/-!
# The integer checker: one step of the first pass, regular disks
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num.Rg
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs
attribute [local irreducible] STEP TU H0 h0 PM endK noarc outside inside sideOK endP uend ucrude
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {E : Ω → PQ} {S : Set (PQ × ℝ × ℝ)} {φ : Ω → ℝ × ℝ}
variable {tab : ℕ} {b : Box} {C : Cell} {F : Fmt}

theorem cond_good {N f : ℕ} {A X : Acc} {a v : ℝ → ℤ → ℝ} (h1 : Good F N X fun p i => a p i + v p i) (h2 : Good F N A a) :
    Good F N (cond (Nat.beq f 0) X A) fun p i => a p i + if f = 0 then v p i else 0 := by
  by_cases hf : f = 0
  · have e : Nat.beq f 0 = true := by rw [beq_dec, decide_eq_true hf]
    rw [e, cond_true]; simpa only [hf, if_true] using h1
  · have e : Nat.beq f 0 = false := by rw [beq_dec, decide_eq_false hf]
    rw [e, cond_false]; simpa only [hf, if_false, add_zero] using h2
theorem dep_end (hF : F.OK) {N : ℕ} {A : Acc} {a : ℝ → ℤ → ℝ} (h : Good F N A a) (sg : Bool) (f : ℕ) {hh k : ℕ} (hk : endOK hh k = true)
    (hhi : (endP hh k).hi ≤ 4 * TU) (hsp : (endP hh k).hi ≤ (endP hh k).lo + TU) {φ : Ω → ℝ × ℝ} (hφ : MeasurePreserving φ μ Rule.U) {z : ℝ → Ω → ℝ} (hz : ∀ p, Measurable (z p))
    (hp : ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ᵐ ω ∂μ, |z p ω - posE hh (φ ω).1 (φ ω).2 p / F.T| ≤ k / F.T) :
    Good F (N + (F.n + 2)) (cond (Nat.beq f 0) (uend F sg hh k A) A) fun p i => a p i + if f = 0 then sgn sg * dg μ F.n (z p) i else 0 := by
  have h1 := h.uend hF sg hk hhi hsp hφ hz hp
  exact cond_good h1 (h.mono (Nat.le_add_right N (F.n + 2)))

/-- both ends of the record `g` are linear, with the hints of the disk record `h` -/
def LR (F : Fmt) (C : Cell) (S : Set (PQ × ℝ × ℝ)) (g h : ℕ) : Prop :=
  ∃ ks ke, endOK (rf h 49 125) ks = true ∧ endOK (rf h 174 125) ke = true ∧ gsl g = (endP (rf h 49 125) ks).lo ∧ gsh g = (endP (rf h 49 125) ks).hi ∧
    gel g = (endP (rf h 174 125) ke).lo ∧ geh g = (endP (rf h 174 125) ke).hi ∧
    ∀ y u v, (y, u, v) ∈ S → ∀ p ∈ Set.Icc (0 : ℝ) 1, |gzs F C g p y - posE (rf h 49 125) u v p / F.T| ≤ ks / F.T ∧ |gze F C g p y - posE (rf h 174 125) u v p / F.T| ≤ ke / F.T

theorem dreg_step' (ht : TabOK tab) (hb : b.OKS S) (hL : Law μ S E φ) (hC : C.OK) (hF : F.OK) {k h : ℕ} {s : DS} (h1 : (dreg tab b C F k h s).ok = true) :
    ∃ g, gi g = rf h 0 14 ∧ g < 2 ^ 223 ∧ (annIn C (gi g) = true → LR F C S g h) ∧ StepOK F C μ E (Yof S) k g s (dreg tab b C F k h s) := by
  unfold LR
  have hφ := hL.law
  have hR := pts hb hL
  unfold dreg at h1 ⊢; beta_reduce at h1 ⊢
  have i0 := rf_lt h 0 14; have f0 := rf_lt h 16 3; have f1 := rf_lt h 19 3; have q0 := rf_lt h 22 27
  generalize rf h 0 14 = idx at *
  generalize rf h 16 3 = fE at *
  generalize rf h 19 3 = fS at *
  generalize rf h 22 27 = q at *
  generalize rf h 49 125 = hs at *
  generalize rf h 174 125 = he at *
  obtain ⟨ks, eks⟩ : ∃ ks, ks = endK tab b C (ptX idx) (ptJ idx) (ptN idx) 0 hs := ⟨_, rfl⟩
  obtain ⟨ke, eke⟩ : ∃ ke, ke = endK tab b C (ptX idx) (ptJ idx) (ptN idx) 1 he := ⟨_, rfl⟩
  rw [← eks, ← eke] at h1 ⊢
  simp only [Bool.and_eq_true, blt_iff, Nat.ble_eq, add', mul'] at h1
  obtain ⟨⟨⟨⟨⟨⟨ok, lt⟩, ok1⟩, ok2⟩, c1⟩, c2⟩, c3⟩ := h1
  have r0 := posE_range ok1 (x := 0) (y := 0) (p := 0) (by simp) (by simp) (by simp)
  have r1 := posE_range ok2 (x := 0) (y := 0) (p := 0) (by simp) (by simp) (by simp)
  have l0 := r0.2.2.2; have l1 := r1.2.2.2
  have tu : (17592186044416 : ℕ) ≤ 4 * TU := by norm_num [TU, NA, STEP]
  have hh1 : (endP hs ks).hi ≤ 4 * TU := by omega
  have hh2 : (endP he ke).hi ≤ 4 * TU := by omega
  have hh3 : (endP hs ks).hi ≤ (endP hs ks).lo + TU := by omega
  have hh4 : (endP he ke).hi ≤ (endP he ke).lo + TU := by omega
  obtain ⟨g, eg⟩ : ∃ g, g = rgp (endP hs ks).lo (endP hs ks).hi (endP he ke).lo (endP he ke).hi (idx + (fE + fS * 2 ^ 3) * 2 ^ 14 + q * 2 ^ 20) := exists_eq
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ := rgp_dec (by omega) (by omega) (by omega) (by omega) i0 f0 f1 q0 eg
  have bd := rgp_223 (by omega) (by omega) (by omega) (by omega) i0 f0 f1 q0 eg
  have half : geh g < gsl g + TU := by rw [d4, d1]; omega
  have T0 := hF.rT_pos
  have key : annIn C idx = true → ∀ y u v, (y, u, v) ∈ S → ∀ p ∈ Set.Icc (0 : ℝ) 1, |gzs F C g p y - posE hs u v p / F.T| ≤ ks / F.T ∧ |gze F C g p y - posE he u v p / F.T| ≤ ke / F.T := by
    intro ha y u v hS p hp
    obtain ⟨x1, y1, -⟩ := hb.pts y u v hS
    have hy : y ∈ Yof S := ⟨u, v, hS⟩
    obtain ⟨α, a1, a2, -, a3⟩ := endK_sound' ht hb hC i0 ha (sg := 0) (h := hs) (by norm_num) (by rw [← eks]; exact r0.1) hS hp
    obtain ⟨β, b1, b2, b3, -⟩ := endK_sound' ht hb hC i0 ha (sg := 1) (h := he) (by norm_num) (by rw [← eke]; exact r1.1) hS hp
    rw [← eks] at a1
    rw [← eke] at b1
    have a3 := a3 rfl; have b3 := b3 rfl
    have p1 := posE_range ok1 x1 y1 hp; have p2 := posE_range ok2 x1 y1 hp
    have a4 := abs_le.1 a1; have b4 := abs_le.1 b1
    have u1 : rad (endP hs ks).lo ≤ α := by have := rad_le.2 p1.2.1; rw [rad_add] at this; linarith
    have u2 : α ≤ rad (endP hs ks).hi := by have := rad_le.2 p1.2.2.1; rw [rad_add] at this; linarith
    have u3 : rad (endP he ke).lo ≤ β := by have := rad_le.2 p2.2.1; rw [rad_add] at this; linarith
    have u4 : β ≤ rad (endP he ke).hi := by have := rad_le.2 p2.2.2.1; rw [rad_add] at this; linarith
    have u5 : rad (endP hs ks).hi ≤ rad (endP he ke).lo := rad_le.2 (by exact_mod_cast c1)
    have E := ends_reg (F := F) (i := gi g) (sl := gsl g) (eh := geh g) hC hp (hR.hex hy) (hR.lo y hy) half (s := α) (e := β) (by rw [d1]; exact u1) (by linarith) (by rw [d4]; exact u4)
      (by rw [d5]; exact a3) (by rw [d5]; exact b3) (by rw [d5]; exact a2) (by rw [d5]; exact b2)
    have conv : ∀ (γ P : ℝ) (k : ℕ), |γ - rad P| ≤ rad k → |F.n * γ / (2 * Real.pi) - P / F.T| ≤ k / F.T := by
      intro γ P k h
      have h := abs_le.1 h
      have w1 := (cell_mono hF (u := P - k) (x := γ)).1.1 (by rw [rad_sub]; linarith)
      have w2 := (cell_mono hF (u := P + k) (x := γ)).2.1 (by rw [rad_add]; linarith)
      rw [abs_le]; rw [sub_div] at w1; rw [add_div] at w2; constructor <;> linarith
    exact ⟨by unfold gzs; rw [E.1]; exact conv _ _ _ a1, by unfold gze; rw [E.2]; exact conv _ _ _ b1⟩
  refine ⟨g, d5, bd, fun ha => ⟨ks, ke, ok1, ok2, d1, d2, d3, d4, key (by rw [← d5]; exact ha)⟩, ⟨ok, by rw [d5]; exact lt, d0, d5.symm, by simp only [add', shl', one_mul, d5], by simp only [add', shl', mul', eg], ?_, ?_, fun ha => ?_⟩⟩
  · simp only [add', beq_dec, d6, Bool.cond_decide]
  · simp only [add', beq_dec, d7, Bool.cond_decide]
  rw [d5] at ha
  have key := key ha
  have gr : GR F C (Yof S) g := by
    refine ⟨by omega, by omega, by omega, by omega, by omega, half, fun y hy p hp => ?_⟩
    obtain ⟨u, v, hS⟩ := hy
    obtain ⟨x1, y1, -⟩ := hb.pts y u v hS
    have p1 := posE_range ok1 x1 y1 hp; have p2 := posE_range ok2 x1 y1 hp
    obtain ⟨k1, k2⟩ := key y u v hS p hp
    have k1 := abs_le.1 k1; have k2 := abs_le.1 k2
    have m : ∀ {u v : ℝ}, u ≤ v → u / F.T ≤ v / F.T := fun h => div_le_div_of_nonneg_right h T0.le
    have q1 := m p1.2.1; have q2 := m p1.2.2.1; have q3 := m p2.2.1; have q4 := m p2.2.2.1
    have q5 : ((endP hs ks).hi : ℝ) / F.T ≤ (endP he ke).lo / F.T := m (by exact_mod_cast c1)
    rw [add_div] at q1 q2 q3 q4
    rw [d1, d2, d3, d4]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  refine ⟨gr, fun N a hN => ?_⟩
  have mS : ∀ p, Measurable fun ω => gzs F C g p (E ω) := fun p => (measurable_zs _ _ _ _ _ _).comp hL.meas
  have mE : ∀ p, Measurable fun ω => gze F C g p (E ω) := fun p => (measurable_ze _ _ _ _ _ _).comp hL.meas
  have G1 := dep_end hF hN true fS ok1 hh1 hh3 hφ mS fun p hp => hL.mem.mono fun ω h => (key _ _ _ h p hp).1
  have G2 := dep_end hF G1 false fE ok2 hh2 hh4 hφ mE fun p hp => hL.mem.mono fun ω h => (key _ _ _ h p hp).2
  have e1 : N + (F.n + 2) + (F.n + 2) = N + 2 * (F.n + 2) := by ring
  rw [e1] at G2
  simpa only [DD, dE, dB, d6, d7, add_assoc] using G2

theorem dreg_step (ht : TabOK tab) (hb : b.OKS S) (hL : Law μ S E φ) (hC : C.OK) (hF : F.OK) {k h : ℕ} {s : DS} (h1 : (dreg tab b C F k h s).ok = true) :
    ∃ g, gi g = rf h 0 14 ∧ StepOK F C μ E (Yof S) k g s (dreg tab b C F k h s) := by
  obtain ⟨g, h1, -, -, h2⟩ := dreg_step' ht hb hL hC hF h1
  exact ⟨g, h1, h2⟩

end SigmaFifteen.Num.Rg
