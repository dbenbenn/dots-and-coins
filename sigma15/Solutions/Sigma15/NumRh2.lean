import Solutions.Sigma15.NumRh1
import Solutions.Sigma15.NumUnit
/-!
# The integer checker, better units: one step of the first pass, tangent disks
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num.Rg
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs Disks Model
attribute [local irreducible] STEP TU H0 h0 PM endK noarc outside inside sideOK endP uend ucrude Num.utan Num.ugap
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {E : Ω → PQ} {S : Set (PQ × ℝ × ℝ)} {φ : Ω → ℝ × ℝ}
variable {tab : ℕ} {b : Box} {C : Cell} {F : Fmt} {Y : Set PQ}

/-! ### The arc -/
theorem rad_half_TU : rad ((TU : ℝ) / 2) = Real.pi := by
  have := rad_half 0 TU; rw [zero_add, rad_TU] at this; rw [this]; unfold rad; ring
theorem rad_abs (u : ℝ) : |rad u| = rad |u| := by
  have h := TU_pos; have hp := Real.pi_pos
  unfold rad; rw [abs_div, abs_mul, abs_of_pos h, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
/-- the angle of the center is the given one -/
theorem cen_eq {i sl eh : ℕ} {y : PQ} (hR : 0 < Rn (ptI i) y) {c R : ℝ} (hR' : 0 ≤ R) (h : y - ptL i = circ R (rad c)) (hc : |c - ((sl : ℝ) + eh) / 2| < TU / 2) : cen i sl eh y = rad c := by
  have h1 : y - ptL i = circ (Rn (ptI i) y) (cen i sl eh y) := cen_spec i sl eh y
  have e : R = Rn (ptI i) y := by
    have := congrArg nsq (h.symm.trans h1)
    rw [SectorAux.nsq_circ, SectorAux.nsq_circ] at this
    exact (pow_left_inj₀ hR' hR.le two_ne_zero).1 this
  rw [e, h1] at h
  have e1 := congrArg Prod.fst h; have e2 := congrArg Prod.snd h
  simp only [circ] at e1 e2
  have h3 : √3 ≠ 0 := by positivity
  have hR0 := hR.ne'
  have e1 : Real.cos (cen i sl eh y) = Real.cos (rad c) := mul_left_cancel₀ hR0 e1
  have e2 : Real.sin (cen i sl eh y) = Real.sin (rad c) := by
    field_simp at e2; exact e2
  have e3 : Real.cos (rad c - cen i sl eh y) = 1 := by rw [Real.cos_sub, e1, e2]; nlinarith [Real.sin_sq_add_cos_sq (rad c)]
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 e3
  have b1 := abs_le.1 (lift_range (rad (((sl : ℝ) + eh) / 2)) (y - ptL i))
  change -Real.pi ≤ cen i sl eh y - _ ∧ cen i sl eh y - _ ≤ Real.pi at b1
  have b2 : |rad c - rad (((sl : ℝ) + eh) / 2)| < Real.pi := by rw [← rad_sub, rad_abs, ← rad_half_TU]; exact rad_lt.2 hc
  have b2 := abs_lt.1 b2
  have hp := Real.pi_pos
  have n1 : (n : ℝ) < 1 := by by_contra hh; push Not at hh; nlinarith
  have n2 : (-1 : ℝ) < n := by by_contra hh; push Not at hh; nlinarith
  have n0 : n = 0 := by
    have : n < 1 := by exact_mod_cast n1
    have : -1 < n := by exact_mod_cast n2
    omega
  rw [n0, Int.cast_zero, zero_mul] at hn; linarith

theorem tan_ends (hF : F.OK) (hC : C.OK) {i sl eh : ℕ} {y : PQ} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Hex) (h1 : 1 ≤ nsq y) {c R τ : ℝ} (hR' : 0 ≤ R) (h : y - ptL i = circ R (rad c))
    (hc : |c - ((sl : ℝ) + eh) / 2| < TU / 2) (hτ : τ < (TU / 4 : ℝ) ^ 2) (hG : ∀ α : ℝ, GG (C.rr p) (rad α) (ptL i) y ≤ 0 ↔ ∃ m : ℤ, (α - c - m * TU) ^ 2 ≤ τ) :
    (τ ≤ 0 ∧ zs F C i sl eh p y = c / F.T ∧ ze F C i sl eh p y = c / F.T) ∨ (0 ≤ τ ∧ zs F C i sl eh p y = (c - √τ) / F.T ∧ ze F C i sl eh p y = (c + √τ) / F.T) := by
  have hR := Rn_pos hy h1 (ptI i)
  have ec := cen_eq hR.1 hR' h hc
  have hs := cen_spec i sl eh y
  have hr := (hC.rrr_mem hp).2.2
  have T0 := TU_pos; have hpi := Real.pi_pos
  have r0 : rad 0 = 0 := by unfold rad; simp
  have key : ∀ w, hw (nsq y) (Rn (ptI i) y) (C.rr p) = rad w → zs F C i sl eh p y = (c - w) / F.T ∧ ze F C i sl eh p y = (c + w) / F.T := fun w e => by
    unfold zs ze st en
    rw [ec, e, ← rad_sub, ← rad_add]
    exact ⟨rad_cell hF _, rad_cell hF _⟩
  have dist : ∀ w, |rad (c + w) - cen i sl eh y| = rad |w| := fun w => by rw [ec, ← rad_sub, rad_abs, add_sub_cancel_left]
  have H0 : 0 ≤ hw (nsq y) (Rn (ptI i) y) (C.rr p) := Real.arccos_nonneg _
  rcases lt_or_ge τ 0 with t0 | t0
  · refine Or.inl ⟨t0.le, ?_⟩
    have g : 0 ≤ GG (C.rr p) (rad (c + 0)) (ptL i) y := by
      by_contra hh
      obtain ⟨m, hm⟩ := (hG _).1 (not_le.1 hh).le
      exact absurd (hm.trans_lt t0) (not_lt.2 (sq_nonneg _))
    have := hw_le_of_GG hr hR.1 hs (by rw [dist, abs_zero, r0]; exact hpi.le) g
    rw [dist, abs_zero] at this
    have k := key 0 (le_antisymm this (by rw [r0]; exact H0))
    rwa [sub_zero, add_zero] at k
  · refine Or.inr ⟨t0, key _ ?_⟩
    have s0 := Real.sqrt_nonneg τ
    have s1 : √τ < TU / 4 := by rw [Real.sqrt_lt' (by positivity)]; exact hτ
    refine le_antisymm ?_ ?_
    · by_contra hh
      push Not at hh
      obtain ⟨v, hv⟩ : ∃ v, v = min (rad ((TU : ℝ) / 2)) (hw (nsq y) (Rn (ptI i) y) (C.rr p)) := ⟨_, rfl⟩
      have v1 : rad √τ < v := by rw [hv]; exact lt_min (rad_lt.2 (by linarith)) hh
      obtain ⟨u, hu⟩ : ∃ u, u = (√τ + v * TU / (2 * Real.pi)) / 2 := ⟨_, rfl⟩
      have ev : rad (v * TU / (2 * Real.pi)) = v := by unfold rad; field_simp
      have u0 : √τ < v * TU / (2 * Real.pi) := rad_lt.1 (by rw [ev]; exact v1)
      have u2 : u < v * TU / (2 * Real.pi) := by linarith
      have u1 : √τ < u := by linarith
      have u3 : v * TU / (2 * Real.pi) ≤ TU / 2 := rad_le.1 (by rw [ev, hv]; exact min_le_left _ _)
      have g : 0 ≤ GG (C.rr p) (rad (c + u)) (ptL i) y := by
        by_contra hg
        obtain ⟨m, hm⟩ := (hG _).1 (not_le.1 hg).le
        have a := abs_le.1 (Real.abs_le_sqrt hm)
        have m1 : (m : ℝ) < 1 := by by_contra hh; push Not at hh; nlinarith
        have m2 : (-1 : ℝ) < m := by by_contra hh; push Not at hh; nlinarith
        have m0 : m = 0 := by
          have : m < 1 := by exact_mod_cast m1
          have : -1 < m := by exact_mod_cast m2
          omega
        rw [m0, Int.cast_zero, zero_mul] at a; linarith
      have au : |u| = u := abs_of_pos (by linarith)
      have := hw_le_of_GG hr hR.1 hs (by rw [dist, au, ← rad_half_TU]; exact rad_le.2 (by linarith)) g
      rw [dist, au] at this
      have k := rad_lt.2 u2
      rw [ev] at k
      have : v ≤ hw (nsq y) (Rn (ptI i) y) (C.rr p) := by rw [hv]; exact min_le_right _ _
      linarith
    · have g : GG (C.rr p) (rad (c + √τ)) (ptL i) y ≤ 0 := (hG _).2 ⟨0, by rw [Int.cast_zero, zero_mul, sub_zero, add_sub_cancel_left, Real.sq_sqrt t0]⟩
      have := le_hw_of_GG hr hR.1 hs (by rw [dist, abs_of_nonneg s0, ← rad_half_TU]; exact rad_le.2 (by linarith)) g
      rwa [dist, abs_of_nonneg s0] at this

/-! ### The numbers -/
theorem tanT_num (z eg gm lc dl w fc df : ℕ) (ok : Bool) : 1 ≤ (tanT z eg gm lc dl w fc df ok).P ∧
    adist (tanT z eg gm lc dl w fc df ok).m0 (tanT z eg gm lc dl w fc df ok).m1 = 2 * (tanT z eg gm lc dl w fc df ok).v := by
  obtain ⟨X, Y, vz, s6, cm, W2, M, P0, v, C2, Q, m, D, -, -, -, -, -, -, -, -, -, -, eQ, -, -, e⟩ := tanT_eq z eg gm lc dl w fc df ok
  rw [e]
  generalize Nat.blt (lane z 10) c0 = q
  dsimp only
  constructor
  · rw [eQ, nmax_eq, nmax_eq, shl', one_mul]
    exact (Nat.one_le_two_pow).trans ((le_max_right _ _).trans (le_max_right _ _))
  · cases q <;> simp only [cond_true, cond_false, adist, add', sub', mul'] <;> omega
theorem tanA_num {b : Box} {C : Cell} {a z zU zV : ℕ} {t : Tan} (ht : t = tanA b C a z zU zV) : 1 ≤ t.P ∧ adist t.m0 t.m1 = 2 * t.v := by
  obtain ⟨ek, uc, ur, vc, vr, Rlo, Rh, eg, w, gm, Rhi, l1, l0, dl, -, -, -, -, -, -, -, -, -, -, -, -, -, -, e⟩ := tanA_eq b C a z zU zV
  rw [e] at ht
  generalize cond (Nat.blt (rngC zV) (5 *' c0)) (a *' STEP +' (vc <<' 40) /' Rlo) (a *' STEP -' (vc <<' 40) /' Rlo) = v1 at ht
  generalize (vr <<' 40) /' Rlo +' (vc <<' 40) /' Rlo -' (vc <<' 40) /' Rhi +' (w *' w *' w) /' (5 <<' 80) +' 80 = v2 at ht
  generalize (Nat.blt (rngC zU +' 2 *' ur <<' 28) (5 *' c0) && Nat.blt (1 <<' 27) Rlo && Nat.ble w (1 <<' 37) && Nat.ble gm (1 <<' 28) && Nat.ble ((vc <<' 40) /' Rlo) (a *' STEP)) = v3 at ht
  rw [ht]; exact tanT_num _ _ _ _ _ _ _ _ _
theorem tan_num {tab : ℕ} {b : Box} {C : Cell} {i a : ℕ} {t : Tan} (ht : t = tan tab b C i a) : 1 ≤ t.P ∧ adist t.m0 t.m1 = 2 * t.v := by
  simp only [tan] at ht; exact tanA_num ht

/-- the roots bound the half width -/
theorem rts_num {m0 m1 P o e hm hl : ℕ} (h1 : max m0 m1 + P + e - o < (hm + 1) * (hm + 1)) (h2 : hl * hl ≤ min m0 m1 - P - e - o) :
    hl ≤ hm ∧ ∀ {τ p u : ℝ}, p ∈ Set.Icc (0 : ℝ) 1 → |u| ≤ 1 → |τ - ((1 - p) * m0 + p * m1 - o + P * u)| ≤ e → (0 ≤ τ → √τ ≤ hm + 1 ∧ (hl : ℝ) ≤ √τ) ∧ (τ ≤ 0 → hl = 0) := by
  have h3 : hl * hl < (hm + 1) * (hm + 1) := by have := min_le_max (a := m0) (b := m1); omega
  refine ⟨by have := Nat.mul_self_lt_mul_self_iff.1 h3; omega, fun {τ p u} hp hu ht => ?_⟩
  obtain ⟨p0, p1⟩ := hp
  have hu := abs_le.1 hu; have ht := abs_le.1 ht
  have P0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have M1 : (m0 : ℝ) ≤ max (m0 : ℝ) m1 := le_max_left _ _
  have M2 : (m1 : ℝ) ≤ max (m0 : ℝ) m1 := le_max_right _ _
  have M3 : min (m0 : ℝ) m1 ≤ m0 := min_le_left _ _
  have M4 : min (m0 : ℝ) m1 ≤ m1 := min_le_right _ _
  have k1 : (max m0 m1 + P + e : ℕ) < (hm + 1) * (hm + 1) + o := by omega
  have k1 : (max (m0 : ℝ) m1) + P + e < (hm + 1) * (hm + 1) + o := by exact_mod_cast k1
  have u1 : τ < (hm + 1) ^ 2 := by nlinarith
  have k2 : hl = 0 ∨ hl * hl + P + e + o ≤ min m0 m1 := by
    rcases Nat.eq_zero_or_pos hl with h | h
    · exact Or.inl h
    · right; have : 0 < hl * hl := Nat.mul_pos h h; omega
  have u2 : hl = 0 ∨ (hl : ℝ) ^ 2 ≤ τ := by
    refine k2.imp_right fun k => ?_
    have k : (hl * hl + P + e + o : ℝ) ≤ min (m0 : ℝ) m1 := by exact_mod_cast k
    nlinarith
  refine ⟨fun t0 => ⟨?_, ?_⟩, fun t0 => ?_⟩
  · exact Real.sqrt_le_iff.2 ⟨by positivity, u1.le⟩
  · rcases u2 with h | h
    · rw [h]; simp
    · exact Real.le_sqrt_of_sq_le h
  · rcases u2 with h | h
    · exact h
    · have : (hl : ℝ) = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (h.trans t0) (sq_nonneg _))
      exact_mod_cast this

theorem dtan_step (ht : TabOK tab) (hb : b.OKS S) (hL : Law μ S E φ) (hC : C.OK) (hF : F.OK) {k h : ℕ} {s : DS} (h1 : (dtan tab b C F k h s).ok = true) :
    ∃ g, gi g = rf h 0 14 ∧ g < 2 ^ 223 ∧ StepOK F C μ E (Yof S) k g s (dtan tab b C F k h s) := by
  have hR := pts hb hL
  unfold dtan at h1 ⊢; beta_reduce at h1 ⊢
  refine dsing_step h1 fun o1 c1 c2 => ?_
  clear h1
  have i0 := rf_lt h 0 14
  generalize rf h 0 14 = idx at *
  generalize rf h 49 13 = a at *
  have K := @tan_num tab b C idx a _ rfl
  have SO := fun ha hk => tan_sound' (idx := idx) (a := a) ht hb hC i0 ha hk
  generalize tan tab b C idx a = t at *
  simp only [Bool.and_eq_true, Nat.ble_eq, add', sub'] at o1 c1 c2 ⊢
  obtain ⟨⟨o1, o2⟩, o3⟩ := o1
  have R1 : max t.m0 t.m1 + t.P + t.e - t.o < ((rts t).hm + 1) * ((rts t).hm + 1) ∧ (rts t).hl * (rts t).hl ≤ min t.m0 t.m1 - t.P - t.e - t.o := by
    have o2 := o2
    unfold rtsOK at o2
    simp only [Bool.and_eq_true, sqOK, Nat.ble_eq, blt_iff, add', sub', mul', nmax_eq, nmin_eq] at o2
    exact ⟨o2.1.2.2, o2.2.1⟩
  generalize rts t = r at *
  obtain ⟨R1, R2⟩ := rts_num R1.1 R1.2
  obtain ⟨P1, vv⟩ := K
  have T0 := hF.rT_pos
  obtain ⟨sl, esl⟩ : ∃ sl, sl = t.fc - t.df - r.hm - 1 := ⟨_, rfl⟩
  obtain ⟨eh, eeh⟩ : ∃ eh, eh = t.fc + t.df + r.hm + 1 := ⟨_, rfl⟩
  obtain ⟨sh, esh⟩ : ∃ sh, sh = t.fc + t.df - r.hl := ⟨_, rfl⟩
  obtain ⟨el, eel⟩ : ∃ el, el = t.fc - t.df + r.hl := ⟨_, rfl⟩
  rw [← esl, ← eeh, ← esh, ← eel]
  rw [← esl, ← eeh] at c2
  rw [← eeh] at c1
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega⟩, fun ha => ?_⟩
  obtain ⟨u, hu, SO⟩ := SO ha o1
  have q1 : (sl : ℝ) + t.df + r.hm + 1 = t.fc := by exact_mod_cast (by omega : sl + t.df + r.hm + 1 = t.fc)
  have q2 : (eh : ℝ) = t.fc + t.df + r.hm + 1 := by exact_mod_cast eeh
  have q3 : (sh : ℝ) + r.hl = t.fc + t.df := by exact_mod_cast (by omega : sh + r.hl = t.fc + t.df)
  have q4 : (el : ℝ) + t.df = t.fc + r.hl := by exact_mod_cast (by omega : el + t.df = t.fc + r.hl)
  have q5 : (eh : ℝ) < sl + TU := by exact_mod_cast c2
  have key : ∀ y x z, (y, x, z) ∈ S → ∀ p ∈ Set.Icc (0 : ℝ) 1, ∃ c τ : ℝ, |c - t.fc| ≤ t.df ∧ |τ - ((1 - p) * t.m0 + p * t.m1 - t.o + t.P * u x z)| ≤ t.e ∧
      ((τ ≤ 0 → r.hl = 0) ∧ (0 ≤ τ → √τ ≤ r.hm + 1 ∧ (r.hl : ℝ) ≤ √τ)) ∧
      ((τ ≤ 0 ∧ zs F C idx sl eh p y = c / F.T ∧ ze F C idx sl eh p y = c / F.T) ∨ (0 ≤ τ ∧ zs F C idx sl eh p y = (c - √τ) / F.T ∧ ze F C idx sl eh p y = (c + √τ) / F.T)) := by
    intro y x z hS p hp
    obtain ⟨c, τ, s1, ⟨R, s2, s3⟩, s4, s5, s6⟩ := SO y x z hS p hp
    obtain ⟨x1, y1, -⟩ := hb.pts y x z hS
    have hy : y ∈ Yof S := ⟨x, z, hS⟩
    have hu1 : |u x z| ≤ 1 := by rcases hu with rfl | rfl | rfl | rfl <;> simp only [abs_neg] <;> assumption
    have W := R2 hp hu1 s4
    refine ⟨c, τ, s1, s4, ⟨W.2, W.1⟩, tan_ends hF hC hp (hR.hex hy) (hR.lo y hy) s2 s3 ?_ s5 s6⟩
    have e : ((sl : ℝ) + eh) / 2 = t.fc := by linarith
    rw [e]
    refine s1.trans_lt ?_
    have : (0 : ℝ) ≤ r.hm := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ t.df := Nat.cast_nonneg _
    linarith
  have gr : InR F C (Yof S) idx sl sh el eh := by
    intro y hy p hp
    obtain ⟨x, z, hS⟩ := hy
    obtain ⟨c, τ, s1, -, ⟨w1, w2⟩, H⟩ := key y x z hS p hp
    have s1 := abs_le.1 s1
    have m : ∀ {u v : ℝ}, u ≤ v → u / F.T ≤ v / F.T := fun h => div_le_div_of_nonneg_right h T0.le
    have hm0 : (0 : ℝ) ≤ r.hm := Nat.cast_nonneg _
    rcases H with ⟨t0, e1, e2⟩ | ⟨t0, e1, e2⟩
    · have w1 : (r.hl : ℝ) = 0 := by exact_mod_cast w1 t0
      rw [e1, e2]
      exact ⟨m (by linarith), m (by linarith), m (by linarith), m (by linarith), le_rfl⟩
    · obtain ⟨w2, w3⟩ := w2 t0
      have := Real.sqrt_nonneg τ
      rw [e1, e2]
      exact ⟨m (by linarith), m (by linarith), m (by linarith), m (by linarith), m (by linarith)⟩
  refine ⟨gr, fun N a' hN => ?_⟩
  have tu : (17592186044416 : ℕ) ≤ 4 * TU := by norm_num [TU, NA, STEP]
  refine (hN.utan hF (μ := μ) false o2 P1 (by omega) (by omega) (by omega) vv hL.law hu (s := fun p ω => zs F C idx sl eh p (E ω)) (e := fun p ω => ze F C idx sl eh p (E ω))
    (fun p => (measurable_zs _ _ _ _ _ _).comp hL.meas) (fun p => (measurable_ze _ _ _ _ _ _).comp hL.meas) fun p hp => hL.mem.mono fun ω h => ?_).mono (by omega)
  obtain ⟨r1, r2, r3, r4, r5⟩ := gr _ ⟨_, _, h⟩ p hp
  refine ⟨le_trans (div_nonneg (Nat.cast_nonneg _) T0.le) r1, r4.trans ?_, ?_⟩
  · rw [div_le_iff₀ T0, mul_assoc, mul_comm (F.n : ℝ), hF.rTnR]
    exact_mod_cast (by omega : eh ≤ 4 * TU)
  · obtain ⟨c, τ, s1, s2, -, H⟩ := key _ _ _ h p hp
    refine ⟨c, τ, s1, s2, H.imp (fun h => ⟨h.1, h.2.1.trans h.2.2.symm⟩) fun h => ⟨h.1, ?_, ?_⟩⟩
    · rw [h.2.1]; field_simp
    · rw [h.2.2]; field_simp

/-- one step of the first pass, with better units -/
theorem dstep2_step (ht : TabOK tab) (hb : b.OKS S) (hL : Law μ S E φ) (hC : C.OK) (hF : F.OK) {k h : ℕ} {s : DS} (h1 : (dstep2 tab b C F k h s).ok = true) :
    ∃ g, gi g = rf h 0 14 ∧ Mk F C S g h ∧ StepOK F C μ E (Yof S) k g s (dstep2 tab b C F k h s) := by
  have m : ∀ {g : ℕ}, g < 2 ^ 223 → Mk F C S g h := fun hg _ h => by rw [rf_mark0 hg] at h; exact absurd h (by norm_num)
  unfold dstep2 at h1 ⊢; beta_reduce at h1 ⊢
  cases hc : Nat.beq (rf h 14 2) 1
  · rw [hc] at h1
    cases hd : Nat.beq (rf h 14 2) 0
    · rw [hd] at h1; obtain ⟨g, a, b, c⟩ := dcru2_step ht hb hL hC hF h1; exact ⟨g, a, m b, c⟩
    · rw [hd] at h1; obtain ⟨g, a, b, c⟩ := dtan_step ht hb hL hC hF h1; exact ⟨g, a, m b, c⟩
  · rw [hc] at h1; exact dreg2_step ht hb hL hC hF h1
end SigmaFifteen.Num.Rg
