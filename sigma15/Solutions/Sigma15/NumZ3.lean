import Solutions.Sigma15.NumZ2
import Solutions.Sigma15.NumRg3
/-!
# The integer checker: one region on the first cell of distances
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs Rule Disks Rg

/-- two families that agree outside a set of points of measure `δ` -/
theorem dig_near {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {f g : ℝ → Ω → ℝ} (hf : BM f) (hg : BM g) (h1 : ∀ t ω, |f t ω - g t ω| ≤ 1)
    {n : ℕ} (hn : 0 < n) (x : ℝ) {B : Set Ω} (hB : MeasurableSet B) (h : ∀ᵐ ω ∂μ, ω ∉ B → ∀ᵐ t : ℝ, f t ω = g t ω) : |dig μ n f x - dig μ n g x| ≤ μ.real B := by
  rw [← dig_sub μ hf hg, (hf.sub hg).dig_fub μ, ← Real.norm_eq_abs]
  have e : μ.real B = ∫ ω, B.indicator (fun _ => (1 : ℝ)) ω ∂μ := by rw [integral_indicator hB]; simp
  rw [e]
  refine norm_integral_le_of_norm_le ((integrable_const (1 : ℝ)).indicator hB) ?_
  filter_upwards [h] with ω hω
  by_cases hb : ω ∈ B
  · rw [Set.indicator_of_mem hb]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 1) (f := fun τ => f ((x + τ) / n) ω - g ((x + τ) / n) ω) fun τ _ => h1 _ _
    simpa using this
  · rw [Set.indicator_of_notMem hb, norm_le_zero_iff]
    have : ∫ τ in (0 : ℝ)..1, (f ((x + τ) / n) ω - g ((x + τ) / n) ω) = ∫ τ in (0 : ℝ)..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_affine hn x (hω hb)] with τ hτ _
      rw [hτ, sub_self]
    rw [this]; simp

theorem measurable_near (C : Cell) : MeasurableSet {y | Near C y} := by
  have : {y | Near C y} = ⋃ idx ∈ nbI, {y : PQ | 4 - 2 * ((ptL idx).1 * y.1 + 3 * (ptL idx).2 * y.2) ≤ 2.7 * C.r1} := by ext y; simp [Near]
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) fun idx _ => measurableSet_le (by fun_prop) measurable_const

/-- the two ends of the arc of the origin, from two angles in a range of less than a turn -/
theorem ends0 {F : Fmt} {C : Cell} {sl eh : ℕ} {p : ℝ} {y : PQ} (hy : y ∈ Hex) (h1 : 1 ≤ nsq y) (h2 : eh < sl + TU) (hr : 0 ≤ C.rr p) {s e : ℝ} (has : rad sl ≤ s) (hse : s ≤ e)
    (heb : e ≤ rad eh) (hs : VV s (ptL 8256) y < 0) (he : 0 < VV e (ptL 8256) y) (gs : C.rr p + (GG 1 s (ptL 8256) y - 1) = 0) (ge : C.rr p + (GG 1 e (ptL 8256) y - 1) = 0) :
    zs F C 8256 sl eh p y = F.n * s / (2 * Real.pi) ∧ ze F C 8256 sl eh p y = F.n * e / (2 * Real.pi) := by
  have hR := Rn_pos hy h1 (ptI 8256)
  have hc := cen_spec 8256 sl eh y
  have hl := Model.lift_range (rad (((sl : ℝ) + eh) / 2)) (y - ptL 8256)
  change |cen 8256 sl eh y - _| ≤ _ at hl
  have hR2 : Rn (ptI 8256) y ^ 2 = nsq y := by rw [Rn_sq]; change nsq (y - ptL 8256) = _; rw [ptL_origin, sub_zero]
  rw [rad_half] at hl
  unfold zs ze st en
  generalize cen 8256 sl eh y = ψ at *
  generalize Rn (ptI 8256) y = R at *
  have R0 := hR.1
  have hab : rad eh - rad sl < 2 * Real.pi := by
    have h3 : (eh : ℝ) < sl + TU := by exact_mod_cast h2
    have := rad_lt.2 h3; rw [rad_add, rad_TU] at this; linarith
  have cs : ∀ α, C.rr p + (GG 1 α (ptL 8256) y - 1) = 0 → Real.cos (α - ψ) = gc (nsq y) R (C.rr p) := fun α g => by
    rw [Rg.GG_eq (show y - ptL 8256 = circ R ψ from hc), hR2] at g
    rcases hr.eq_or_lt with h | h
    · rw [← h] at g ⊢
      have : R * Real.cos (α - ψ) = 0 := by linarith
      rw [gc]; simp [(mul_eq_zero.1 this).resolve_left R0.ne']
    · unfold gc; rw [hR2]; field_simp; linear_combination (-(C.rr p)) * g
  have ce := cs e ge; have cs := cs s gs
  have g0 : 0 ≤ gc (nsq y) R (C.rr p) := by unfold gc; rw [hR2]; exact div_nonneg (by linarith [pow_two_nonneg (C.rr p)]) (by positivity)
  have g1 : gc (nsq y) R (C.rr p) ≤ 1 := by rw [← ce]; exact Real.cos_le_one _
  have ch : Real.cos (hw (nsq y) R (C.rr p)) = gc (nsq y) R (C.rr p) := Real.cos_arccos (by linarith) g1
  have h0 : 0 ≤ hw (nsq y) R (C.rr p) := Real.arccos_nonneg _
  have h9 : hw (nsq y) R (C.rr p) ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.2 g0
  generalize hw (nsq y) R (C.rr p) = w at *
  have hp := Real.pi_pos
  have sh : 0 ≤ Real.sin w := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  rw [Rg.VV_eq (show y - ptL 8256 = circ R ψ from hc)] at hs he
  have hs := neg_of_mul_neg_right hs R0.le
  have he := pos_of_mul_pos_right he R0.le
  obtain ⟨k, hk⟩ : ∃ k : ℤ, e - ψ = 2 * k * Real.pi + w := by
    obtain ⟨k, h | h⟩ := Real.cos_eq_cos_iff.1 (ch.trans ce.symm)
    · exact ⟨k, h⟩
    · rw [h, show 2 * (k : ℝ) * Real.pi - w = -w + k * (2 * Real.pi) by ring, Real.sin_add_int_mul_two_pi, Real.sin_neg] at he
      linarith
  obtain ⟨j, hj⟩ : ∃ j : ℤ, s - ψ = 2 * j * Real.pi - w := by
    obtain ⟨k, h | h⟩ := Real.cos_eq_cos_iff.1 (ch.trans cs.symm)
    · rw [h, show 2 * (k : ℝ) * Real.pi + w = w + k * (2 * Real.pi) by ring, Real.sin_add_int_mul_two_pi] at hs
      linarith
    · exact ⟨k, h⟩
  have lt1 : ∀ k : ℤ, |(k : ℝ) * (2 * Real.pi)| < 2 * Real.pi → k = 0 := fun k hk => by
    rw [abs_mul, abs_of_pos Real.two_pi_pos] at hk
    have : |(k : ℝ)| < 1 := by by_contra q; nlinarith
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
  have kj : k - j = 0 := lt1 _ (by push_cast; rw [abs_lt]; constructor <;> linarith)
  obtain rfl : k = j := by omega
  have hl := abs_le.1 hl
  have k0 : k = 0 := lt1 _ (by rw [abs_lt]; constructor <;> linarith)
  subst k0
  simp only [Int.cast_zero, mul_zero, zero_mul, zero_add, zero_sub] at hj hk
  rw [← hk]
  constructor
  · rw [hk, show ψ - w = s by linarith]
  · rw [show ψ + (e - ψ) = e by ring]

theorem bm_comp {Ω : Type*} [MeasurableSpace Ω] {E : Ω → PQ} {f : ℝ → PQ → ℝ} (hf : BM f) (hE : Measurable E) : BM fun t ω => f t (E ω) :=
  ⟨hf.meas.comp (measurable_fst.prodMk (hE.comp measurable_snd)), let ⟨C, h⟩ := hf.bd; ⟨C, fun t ω => h t _⟩⟩

theorem cen_bd {i0 sl eh : ℕ} (he : sl + eh ≤ 6 * TU) (y : PQ) : |cen i0 sl eh y| ≤ 2 * Real.pi * ((MW : ℕ) - 1) - Real.pi / 2 := by
  have hp := Real.pi_pos
  have hl := abs_le.1 (Model.lift_range (rad (((sl : ℝ) + eh) / 2)) (y - ptL i0))
  change -_ ≤ cen i0 sl eh y - _ ∧ cen i0 sl eh y - _ ≤ _ at hl
  have a : rad (((sl : ℝ) + eh) / 2) ≤ rad (3 * TU) := rad_le.2 (by
    have : (sl : ℝ) + eh ≤ 6 * TU := by exact_mod_cast he
    linarith)
  have b : rad 0 ≤ rad (((sl : ℝ) + eh) / 2) := rad_le.2 (by positivity)
  have e : rad (3 * TU) = 6 * Real.pi := by
    have := rad_TU; unfold rad at this ⊢; rw [show 2 * Real.pi * (3 * (TU : ℝ)) / TU = 3 * (2 * Real.pi * TU / TU) by ring, this]; ring
  have e0 : rad 0 = 0 := by unfold rad; simp
  rw [e] at a; rw [e0] at b
  norm_num [MW]; rw [abs_le]; constructor <;> linarith

/-- the string of `1 -` the arc of the origin -/
theorem dig_dN0 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {E : Ω → PQ} {Y : Set PQ} (hR : Pts μ E Y) {F : Fmt} (hF : F.OK) {C : Cell} (h1 : C.r1 ≤ 1 / 16) {p : ℝ}
    (hr : 0 < C.rr p) (hr1 : C.rr p ≤ C.r1) {i0 sl eh : ℕ} (hi0 : ptI i0 = (0, 0)) (he : sl + eh ≤ 6 * TU) (i : ℤ) :
    |dN μ F.n E (C.rr p) i - (1 + (dg μ F.n (fun ω => zs F C i0 sl eh p (E ω)) i - dg μ F.n (fun ω => ze F C i0 sl eh p (E ω)) i))| ≤ μ.real {ω | Near C (E ω)} := by
  have hn : 0 < F.n := by have := hF.n64; omega
  have hp := Real.pi_pos
  have cb := cen_bd (i0 := i0) he
  have ms : Measurable fun ω => zs F C i0 sl eh p (E ω) := (measurable_zs F C i0 sl eh p).comp hR.meas
  have me : Measurable fun ω => ze F C i0 sl eh p (E ω) := (measurable_ze F C i0 sl eh p).comp hR.meas
  have rng : ∀ y ∈ Y, zs F C i0 sl eh p y ≤ ze F C i0 sl eh p y ∧ ze F C i0 sl eh p y ≤ zs F C i0 sl eh p y + F.n ∧ |zs F C i0 sl eh p y| + F.n ≤ (MW : ℕ) * F.n ∧
      |ze F C i0 sl eh p y| + F.n ≤ (MW : ℕ) * F.n := fun y hy => ends_range (n := F.n) (M := MW) (φ := cen i0 sl eh y) hr (Rn_pos (hR.hex hy) (hR.lo y hy) (ptI i0)).1 (Rn_pos (hR.hex hy) (hR.lo y hy) (ptI i0)).2 (cb y)

  have A := dig_arc μ (n := F.n) (M := MW) hn ms me (hR.mem.mono fun ω h => (rng _ h).1) (hR.mem.mono fun ω h => (rng _ h).2.1) (hR.mem.mono fun ω h => (rng _ h).2.2.1)
    (hR.mem.mono fun ω h => (rng _ h).2.2.2) i
  have b2 := bm_arc F.n ms me
  have b1 : BM fun t ω => fN (circ (C.rr p) (2 * Real.pi * t)) (E ω) :=
    bm_comp (bm_good good_fN (C.rr p)) hR.meas
  have e : 1 + (dg μ F.n (fun ω => zs F C i0 sl eh p (E ω)) i - dg μ F.n (fun ω => ze F C i0 sl eh p (E ω)) i) =
      dig μ F.n (fun t ω => 1 - arcInd F.n (zs F C i0 sl eh p (E ω)) (ze F C i0 sl eh p (E ω)) (F.n * t)) i := by
    rw [dig_sub μ (bm_const 1) b2, A, dig_one]; unfold arcStr dg; rw [turns_sub]; ring
  rw [e]
  refine dig_near b1 ((bm_const 1).sub b2) (fun t ω => ?_) hn i (hR.meas (measurable_near C)) ?_
  · unfold fN arcInd; split_ifs <;> norm_num
  filter_upwards [hR.mem] with ω hy hnr
  have hnr : ¬ Near C (E ω) := hnr
  generalize E ω = y at hy hnr ⊢
  have P := Rn_pos (hR.hex hy) (hR.lo y hy) (ptI i0)
  filter_upwards [(disk_arc hn (φ := cen i0 sl eh y) hr P.1 P.2).1] with t ht
  rw [← cen_spec i0 sl eh y] at ht
  have F1 := fN_eq (x := circ (C.rr p) (2 * Real.pi * t)) (hR.hi y hy) {(0, 0)} fun a ha => by
    by_contra q
    exact hnr (near_of_arc h1 hr hr1 (hR.hi y hy) (by simpa using q) ha)
  rw [F1]
  simp only [Finset.sum_singleton, Finset.erase_singleton, Finset.sum_empty, zero_div, add_zero]
  congr 1
  have q : circ (C.rr p) (2 * Real.pi * t) - (y - latPt (ptI i0).1 (ptI i0).2) = circ (C.rr p) (2 * Real.pi * t) + latPt 0 0 - y := by
    rw [hi0, show latPt 0 0 = 0 by simp [latPt]]; abel
  rw [q] at ht
  unfold Disks.dN
  by_cases c : nsq (circ (C.rr p) (2 * Real.pi * t) + latPt 0 0 - y) ≤ nsq y
  · rw [if_pos c]; exact (ht.1 c).symm
  · rw [if_neg c]
    have := mt ht.2 c
    unfold zs ze
    unfold arcInd at this ⊢
    split_ifs at this ⊢ with g
    · exact absurd rfl this
    · rfl

/-- a mixture of one string: only a charge -/
theorem mix1_spec {F : Fmt} (hF : F.OK) {s : S4} {a b : ℝ → ℤ → ℝ} (hs : s.Spec F b) {e : ℕ} (he : e ≤ 2 ^ 47) (ha : ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ i, |a p i - b p i| ≤ e / F.T)
    (h4 : s4OK F (S4.mix F e (S4.addw 65536 s S4.zero)) = true) : (S4.mix F e (S4.addw 65536 s S4.zero)).Spec F a := by
  refine mix_spec hF [(65536, s)] (fun _ => b) (fun j hj => ?_) (by simp) he (fun p hp i => ?_) h4
  · obtain rfl : j = 0 := by simpa using hj
    exact hs
  · have := ha p hp i
    simp only [List.length_singleton, Finset.univ_unique, Finset.sum_singleton]
    change |a p i - ((65536 : ℕ) : ℝ) / 2 ^ 16 * b p i| ≤ _
    rwa [show ((65536 : ℕ) : ℝ) / 2 ^ 16 = 1 by norm_num, one_mul]

/-- **One region on the first cell of distances**: the four strings describe the digits of `N` for the random point `E`. -/
theorem region0_sound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {tab : ℕ} {b : Box} {C : Cell} {S : Set (PQ × ℝ × ℝ)} {E : Ω → PQ} {φ : Ω → ℝ × ℝ}
    {F : Fmt} {hs he m : ℕ} (ht : TabOK tab) (hb : b.OKS S) (hL : Law μ S E φ) (hC : C.OK0) (hF : F.OK) (hm : μ.real {ω | Near C (E ω)} ≤ m / 2 ^ 20)
    (h : region0OK tab b C F hs he m = true) (h4 : s4OK F (region0 tab b C F hs he m) = true) :
    (region0 tab b C F hs he m).SpecP F C fun p i => dN μ F.n E (C.rr p) i := by
  have hR := pts hb hL
  have hTr : (0 : ℝ) < F.T := hF.rT_pos
  unfold region0OK acc0 at h
  unfold region0 acc0 at h4 ⊢
  obtain ⟨ks, eks⟩ : ∃ ks, ks = endK0 tab b C 0 hs := ⟨_, rfl⟩
  obtain ⟨ke, eke⟩ : ∃ ke, ke = endK0 tab b C 1 he := ⟨_, rfl⟩
  rw [← eks, ← eke] at h h4 ⊢
  beta_reduce at h
  simp only [Bool.and_eq_true, blt_iff, Nat.ble_eq, add'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨ok1, ok2⟩, c1⟩, c2⟩, c3⟩, run, s4⟩, r24⟩, ch⟩ := h
  have r0 := posE_range ok1 (x := 0) (y := 0) (p := 0) (by simp) (by simp) (by simp)
  have r1 := posE_range ok2 (x := 0) (y := 0) (p := 0) (by simp) (by simp) (by simp)
  have l0 := r0.2.2.2; have l1 := r1.2.2.2
  have h16 : C.r1 ≤ 1 / 16 := by
    unfold Cell.r1; rw [div_le_iff₀ (by norm_num)]
    norm_num; exact r24
  have tu : 6 * TU = 41450611820544 := by norm_num [TU, NA, STEP]
  have tu' : TU = 6908435303424 := by norm_num [TU, NA, STEP]
  obtain ⟨sl, esl⟩ : ∃ sl, sl = (endP hs ks).lo := ⟨_, rfl⟩
  obtain ⟨eh, eeh⟩ : ∃ eh, eh = (endP he ke).hi := ⟨_, rfl⟩
  have key : ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ y u v, (y, u, v) ∈ S → |zs F C 8256 sl eh p y - posE hs u v p / F.T| ≤ ks / F.T ∧ |ze F C 8256 sl eh p y - posE he u v p / F.T| ≤ ke / F.T := by
    intro p hp y u v hS
    obtain ⟨x1, y1, -⟩ := hb.pts y u v hS
    have hy : y ∈ Yof S := ⟨u, v, hS⟩
    obtain ⟨α, a1, a2, -, a3⟩ := endK0_sound ht hb hC (by simpa using r24) (sg := 0) (h := hs) (by norm_num) (by rw [← eks]; exact r0.1) hS hp
    obtain ⟨β, b1, b2, b3, -⟩ := endK0_sound ht hb hC (by simpa using r24) (sg := 1) (h := he) (by norm_num) (by rw [← eke]; exact r1.1) hS hp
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
    have G := ends0 (F := F) (sl := sl) (eh := eh) (hR.hex hy) (hR.lo y hy) (by rw [esl, eeh]; exact c2) (hC.rr_mem hp).1 (s := α) (e := β) (by rw [esl]; exact u1) (by linarith) (by rw [eeh]; exact u4)
      a3 b3 a2 b2
    have conv : ∀ (γ P : ℝ) (k : ℕ), |γ - rad P| ≤ rad k → |F.n * γ / (2 * Real.pi) - P / F.T| ≤ k / F.T := by
      intro γ P k h
      have h := abs_le.1 h
      have w1 := (cell_mono hF (u := P - k) (x := γ)).1.1 (by rw [rad_sub]; linarith)
      have w2 := (cell_mono hF (u := P + k) (x := γ)).2.1 (by rw [rad_add]; linarith)
      rw [abs_le]; rw [sub_div] at w1; rw [add_div] at w2; constructor <;> linarith
    rw [G.1, G.2]
    exact ⟨conv _ _ _ a1, conv _ _ _ b1⟩
  have G1 := (good_zero hF).uend hF true ok1 (by omega) (by omega) hL.law (z := fun p ω => zs F C 8256 sl eh p (E ω)) (fun p => (measurable_zs F C 8256 sl eh p).comp hR.meas)
    fun p hp => hL.mem.mono fun ω h => (key p hp _ _ _ h).1
  have G2 := G1.uend hF false ok2 (by omega) (by omega) hL.law (z := fun p ω => ze F C 8256 sl eh p (E ω)) (fun p => (measurable_ze F C 8256 sl eh p).comp hR.meas)
    fun p hp => hL.mem.mono fun ω h => (key p hp _ _ _ h).2
  have n15 := hF.n1536
  have G3 := G2.finish hF (by norm_num; omega) run s4
  obtain ⟨a, ea, G4⟩ : ∃ a : ℝ → ℤ → ℝ, (∀ p i, a p i = 1 + (dg μ F.n (fun ω => zs F C 8256 sl eh p (E ω)) i - dg μ F.n (fun ω => ze F C 8256 sl eh p (E ω)) i)) ∧
      (finish F (uend F false he ke (uend F true hs ks Acc.zero))).Spec F a := ⟨_, fun p i => by simp only [sgn]; norm_num; ring, G3⟩
  refine ⟨fun p i => if 0 < C.rr p then dN μ F.n E (C.rr p) i else a p i, mix1_spec hF G4 (by norm_num; exact ch) (fun p hp i => ?_) h4, fun p _ h0 i => if_pos h0⟩
  have c0 := le_cdiv (F.T * m) (b := 1048576) (by norm_num)
  have c1 : (m : ℝ) / 2 ^ 20 ≤ chg0 F m / F.T := by
    rw [le_div_iff₀ hTr]; unfold chg0; simp only [mul']; push_cast at c0 ⊢; norm_num at c0 ⊢; linarith
  split_ifs with h0
  · rw [ea]
    exact (dig_dN0 hR hF h16 h0 (hC.rr_mem hp).2 (sl := sl) (eh := eh) (by simp [ptI]) (by omega) i).trans (hm.trans c1)
  · rw [sub_self, abs_zero]; positivity
end SigmaFifteen.Num
