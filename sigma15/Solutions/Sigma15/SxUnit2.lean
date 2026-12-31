import Solutions.Sigma15.SxGood6
/-!
# Up to 16384 tiles: deposits of an interval whose mean length and mean tails are known; a gap or a small lens
Copy of `NumUnit2.lean` for the unit and the accumulators of `SxDef.lean`, made by `native/pairs/clone`.
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.NF
open SigmaFifteen.Num hiding sq
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs Rule

variable {F : Fmt} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
/-- **An interval** `[s, e]` between the positions `lo` and `hi`, or a point: `t0`, `t1` describe the mean length, `g0`, `g1` the mean parts after the grid angles. -/
theorem good_interval1 (hF : F.OK) {N : ℕ} {A : Acc} {a : ℝ → ℤ → ℝ} (h : Good F N A a) (sg : Bool) {lo hi : ℕ} (hlh : lo ≤ hi) (hhi : hi ≤ 4 * TU) (hsp : hi ≤ lo + TU)
    {t0 t1 k0 : ℕ} {g0 g1 κ : ℕ → ℕ} (bt0 : t0 ≤ 2 ^ 48) (bt1 : t1 ≤ 2 ^ 48) (bk : k0 ≤ 2 ^ 48)
    (bg : ∀ x, F.T * x ≤ hi → g0 x ≤ 2 ^ 48 ∧ g1 x ≤ 2 ^ 48 ∧ κ x ≤ 2 ^ 48)
    {s e : ℝ → Ω → ℝ} (hsm : ∀ p, Measurable (s p)) (hem : ∀ p, Measurable (e p)) {c1 c2 : ℝ}
    (hp : ∀ p ∈ Set.Icc (0 : ℝ) 1, (∀ᵐ ω ∂μ, c1 ≤ s p ω ∧ s p ω ≤ e p ω ∧ e p ω ≤ c2 ∧ (s p ω = e p ω ∨ ((lo : ℝ) ≤ F.T * s p ω ∧ F.T * e p ω ≤ hi))) ∧
      |∫ ω, (F.T * e p ω - F.T * s p ω) ∂μ - ((1 - p) * t0 + p * t1)| ≤ k0 ∧
      ∀ x : ℕ, F.T * x ≤ hi → |∫ ω, (pp (F.T * e p ω - (F.T * x : ℕ)) - pp (F.T * s p ω - (F.T * x : ℕ))) ∂μ - ((1 - p) * g0 x + p * g1 x)| ≤ κ x) :
    Good F (N + (F.n + 2)) (Acc.loop F sg g0 g1 (fun _ => 0) κ (hi / F.T - lo / F.T) (lo / F.T) (A.first F sg (lo / F.T) t0 t1 k0))
      fun p i => a p i + sgn sg * (dg μ F.n (e p) i - dg μ F.n (s p) i) := by
  have hT := hF.tile_pos
  have hT' : (0 : ℝ) < F.T := by exact_mod_cast hT
  obtain ⟨d1, d2, d3, d4⟩ := tiles hF hlh hhi hsp
  have hx1 : ∀ x, x ≤ hi / F.T → F.T * x ≤ hi := fun x hx => (Nat.mul_le_mul_left _ hx).trans (Nat.mul_div_le _ _)
  have main := h.add (good_tails1 (F := F) hF sg false (i0 := lo / F.T) (m := hi / F.T - lo / F.T) (t0 := t0) (t1 := t1) (k0 := k0)
    (g0 := g0) (g1 := g1) (h := fun _ => 0) (κ := κ)
    (D := fun p i => dgt μ (e p) i - dgt μ (s p) i) (T := fun p x => ∫ ω, (pp (F.T * e p ω - F.T * x) - pp (F.T * s p ω - F.T * x)) ∂μ) d2 (d3.trans_le d4)
    bt0 bt1 bk (fun x _ hx => ?_) fun p hpI => ?_)
  · rw [← loop_add] at main
    refine (main.mono (N' := N + (F.n + 2)) (by omega)) |> fun h => ?_
    have e : (fun (p : ℝ) (i : ℤ) => a p i + sgn sg * (dg μ F.n (e p) i - dg μ F.n (s p) i)) =
        fun p i => a p i + sgn sg * (turns F.n MW ((fun p i => dgt μ (e p) i - dgt μ (s p) i) p) i - if false = true then 5 else 0) := by
      ext p i
      simp only [dg, Bool.false_eq_true, if_false, turns_sub]; ring
    rw [e]; exact h
  · obtain ⟨b1, b2, b3⟩ := bg x (hx1 x (by omega))
    exact ⟨b1, b2, Nat.zero_le _, b3⟩
  obtain ⟨ae1, e0, eg⟩ := hp p hpI
  have is : Integrable (s p) μ := int_of_mem (hsm p) (ae1.mono fun ω ⟨h1, h2, h3, _⟩ => ⟨h1, h2.trans h3⟩)
  have ie : Integrable (e p) μ := int_of_mem (hem p) (ae1.mono fun ω ⟨h1, h2, h3, _⟩ => ⟨h1.trans h2, h3⟩)
  have is' : Integrable (fun ω => F.T * s p ω) μ := is.const_mul _
  have ie' : Integrable (fun ω => F.T * e p ω) μ := ie.const_mul _
  have tail : ∀ x : ℝ, ∫ ω, (pp (F.T * e p ω - F.T * x) - pp (F.T * s p ω - F.T * x)) ∂μ = F.T * ∫ ω, pp (e p ω - x) ∂μ - F.T * ∫ ω, pp (s p ω - x) ∂μ := fun x => by
    rw [integral_sub (integrable_pp μ ie' _) (integrable_pp μ is' _), ← integral_const_mul, ← integral_const_mul]
    congr 1 <;> (congr 1; ext ω; rw [pp_scale hT', mul_sub])
  refine ⟨fun i => ?_, fun x hx => ?_, ∫ ω, (F.T * e p ω - F.T * s p ω) ∂μ - ((1 - p) * t0 + p * t1), e0, fun x hx => ?_, fun x hx hx' => ?_⟩
  · rw [tail, tail, dgt_tail hF ie, dgt_tail hF is]; ring
  · have hx1 : (hi : ℝ) ≤ F.T * x := by
      have h1 : ((hi / F.T : ℕ) : ℤ) + 1 ≤ x := by rw [← d3]; push_cast; push_cast at hx; omega
      have h2 := (Nat.lt_mul_div_succ hi hT).le
      have h3 : ((hi / F.T : ℕ) : ℝ) + 1 ≤ x := by have := (Int.cast_le (R := ℝ)).2 h1; push_cast at this ⊢; exact this
      calc (hi : ℝ) ≤ F.T * (((hi / F.T : ℕ) : ℝ) + 1) := by exact_mod_cast h2
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 hT'.le
    rw [integral_congr_ae (g := fun _ => 0) (ae1.mono fun ω hω => ?_)]
    · simp
    · obtain ⟨-, h1, -, h2 | ⟨-, h2⟩⟩ := hω
      · beta_reduce; rw [h2, sub_self]
      · have := mul_le_mul_of_nonneg_left h1 hT'.le
        beta_reduce; rw [pp_of_nonpos (by linarith), pp_of_nonpos (by linarith), sub_self]
  · have hx0 : (x : ℝ) ≤ ((lo / F.T : ℕ) : ℝ) := by have := (Int.cast_le (R := ℝ)).2 hx; rwa [Int.cast_natCast] at this
    have hx1 : F.T * (x : ℝ) ≤ lo := by
      calc F.T * (x : ℝ) ≤ F.T * ((lo / F.T : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hx0 hT'.le
        _ ≤ _ := by rw [mul_comm]; exact_mod_cast d1
    rw [integral_congr_ae (g := fun ω => F.T * e p ω - F.T * s p ω) (ae1.mono fun ω hω => ?_)]
    · simp only [Bool.false_eq_true, if_false]; ring
    · obtain ⟨-, h1, -, h2 | ⟨h2, -⟩⟩ := hω
      · beta_reduce; rw [h2, sub_self, sub_self]
      · have := mul_le_mul_of_nonneg_left h1 hT'.le
        beta_reduce; rw [pp_of_nonneg (by linarith), pp_of_nonneg (by linarith)]; ring
  · have := eg x (hx1 x (by omega))
    push_cast at this ⊢
    simpa only [sub_zero] using this

/-! ### A gap or a small lens -/
theorem good_interval (hF : F.OK) {N : ℕ} {A : Acc} {a : ℝ → ℤ → ℝ} (h : Good F N A a) (sg : Bool) {lo hi : ℕ} (hlh : lo ≤ hi) (hhi : hi ≤ 4 * TU) (hsp : hi ≤ lo + TU)
    {t0 t1 k0 : ℕ} {g0 g1 κ : ℕ → ℕ} (bt0 : t0 ≤ 2 ^ 48) (bt1 : t1 ≤ 2 ^ 48) (bk : k0 ≤ 2 ^ 48)
    (bg : ∀ x, F.T * x ≤ hi → g0 x ≤ 2 ^ 48 ∧ g1 x ≤ 2 ^ 48 ∧ κ x ≤ 2 ^ 48)
    {s e : ℝ → Ω → ℝ} (hsm : ∀ p, Measurable (s p)) (hem : ∀ p, Measurable (e p)) {c1 c2 : ℝ}
    (hp : ∀ p ∈ Set.Icc (0 : ℝ) 1, (∀ᵐ ω ∂μ, c1 ≤ s p ω ∧ s p ω ≤ e p ω ∧ e p ω ≤ c2 ∧ (s p ω = e p ω ∨ ((lo : ℝ) ≤ F.T * s p ω ∧ F.T * e p ω ≤ hi))) ∧
      |∫ ω, (F.T * e p ω - F.T * s p ω) ∂μ - ((1 - p) * t0 + p * t1)| ≤ k0 ∧
      ∀ x : ℕ, F.T * x ≤ hi → |∫ ω, (pp (F.T * e p ω - (F.T * x : ℕ)) - pp (F.T * s p ω - (F.T * x : ℕ))) ∂μ - ((1 - p) * g0 x + p * g1 x)| ≤ κ x ∧
        |(∫ ω, (F.T * e p ω - F.T * s p ω) ∂μ - ((1 - p) * t0 + p * t1)) -
          (∫ ω, (pp (F.T * e p ω - (F.T * x : ℕ)) - pp (F.T * s p ω - (F.T * x : ℕ))) ∂μ - ((1 - p) * g0 x + p * g1 x))| ≤ κ x) :
    Good F (N + (F.n + 2)) (Acc.loop F sg g0 g1 (fun _ => 0) κ (hi / F.T - lo / F.T) (lo / F.T) (A.first F sg (lo / F.T) t0 t1 k0))
      fun p i => a p i + sgn sg * (dg μ F.n (e p) i - dg μ F.n (s p) i) := by
  refine good_interval1 (c1 := c1) (c2 := c2) hF h sg hlh hhi hsp bt0 bt1 bk bg hsm hem fun p hpI => ?_
  obtain ⟨h1, h2, h3⟩ := hp p hpI
  exact ⟨h1, h2, fun x hx => (h3 x hx).1⟩

theorem gapIn_loop (F : Fmt) (sg : Bool) (s0 s1 k m i : ℕ) (A : Acc) : gapIn F sg s0 s1 k m i A =
    Acc.loop F sg (fun _ => s0) (fun _ => s1) (fun _ => 0) (fun _ => k) m i A := by
  induction m generalizing i A with
  | zero => rfl
  | succ m ih => rw [gapIn, Acc.loop, ih]

theorem adist_tri (a b z : ℕ) : adist a b ≤ adist a z + adist b z := by simp only [adist, add', sub']; omega
/-- the deviation of an end, read off from its ranges -/
theorem endP_width {hh k : ℕ} (hk : endOK hh k = true) (t : ℕ) :
    ((endP hh k).hi + t - ((endP hh k).lo + t)) / 2 - ((endP hh 0).hi - (endP hh 0).lo) / 2 = k ∧
      4096 * adist (fld hh 41) h0 ≤ (endP hh k).P ∧ 4096 * adist (fld hh 69) h0 ≤ (endP hh k).P ∧ 4096 * adist (fld hh 97) h0 = (endP hh k).v ∧
      (endP hh 0).x0 = (endP hh k).x0 ∧ (endP hh 0).x1 = (endP hh k).x1 := by
  simp only [endOK, Bool.and_eq_true] at hk
  have hk := Nat.le_of_ble_eq_true hk.1
  simp only [endP, nmax_eq, add', sub', mul', mod'] at hk ⊢
  generalize adist (fld hh 41) h0 = p at *
  generalize adist (fld hh 69) h0 = q at *
  generalize adist (fld hh 97) h0 = v at *
  generalize hh % 8192 * STEP + 4096 * fld hh 13 = f at *
  generalize H0 = z at *
  refine ⟨?_, ?_, ?_, trivial, trivial, trivial⟩ <;> omega

/-- the arithmetic of a mean length -/
theorem gap_arith {p L0 L1 l0 l1 c ε h k z I J t0 t1 : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (a0 : l0 ≤ L0 ∧ L0 ≤ l0 + 1) (a1 : l1 ≤ L1 ∧ L1 ≤ l1 + 1)
    (hI : (1 - p) * L0 + p * L1 - ε - 1 / 4 ≤ I ∧ I ≤ (1 - p) * L0 + p * L1 + c) (hJ : |J - I| ≤ k) (hc : 0 ≤ c) (hε : 0 ≤ ε) (h1 : 2 * h ≤ c + ε) (hz : 0 ≤ z)
    (b0 : l0 + c - h ≤ t0 ∧ t0 ≤ l0 + c - h + z) (b1 : l1 + c - h ≤ t1 ∧ t1 ≤ l1 + c - h + z) : |J - ((1 - p) * t0 + p * t1)| ≤ k + (c + ε) - h + z + 2 := by
  obtain ⟨p0, p1⟩ := hp
  have q0 : 0 ≤ 1 - p := by linarith
  have c1 := mul_le_mul_of_nonneg_left a0.1 q0
  have c2 := mul_le_mul_of_nonneg_left a0.2 q0
  have c3 := mul_le_mul_of_nonneg_left a1.1 p0
  have c4 := mul_le_mul_of_nonneg_left a1.2 p0
  have c5 := mul_le_mul_of_nonneg_left b0.1 q0
  have c6 := mul_le_mul_of_nonneg_left b0.2 q0
  have c7 := mul_le_mul_of_nonneg_left b1.1 p0
  have c8 := mul_le_mul_of_nonneg_left b1.2 p0
  rw [abs_le] at hJ ⊢
  constructor <;> linarith

theorem ugap_eq (F : Fmt) (sg : Bool) (ha hb al ah bl bh ta tb : ℕ) (A : Acc) {p' q' v ka kb k P m c ε xb0 xb1 xa0 xa1 l0 l1 t0 t1 k0 : ℕ}
    (hp : p' = 4096 * adist (fld hb 41) (fld ha 41)) (hq : q' = 4096 * adist (fld hb 69) (fld ha 69)) (hv : v = 4096 * adist (fld hb 97) (fld ha 97))
    (hka : (ah - al) / 2 - ((endP ha 0).hi - (endP ha 0).lo) / 2 = ka) (hkb : (bh - bl) / 2 - ((endP hb 0).hi - (endP hb 0).lo) / 2 = kb) (hk : k = ka + kb)
    (xb0' : (endP hb 0).x0 + tb = xb0) (xb1' : (endP hb 0).x1 + tb = xb1) (xa0' : (endP ha 0).x0 + ta = xa0) (xa1' : (endP ha 0).x1 + ta = xa1)
    (hP : P = max (max p' q') 1) (hm : m = min p' q') (hc : c = min (cdiv m 2) (cdiv (m * m) (12 * P))) (hε : ε = min (cdiv v 2) (cdiv (v * v) (4 * P)))
    (hl0 : l0 = law xb0 xa0 P + c) (hl1 : l1 = law xb1 xa1 P + c) (ht0 : t0 = l0 - (ε + c) / 2) (ht1 : t1 = l1 - (ε + c) / 2)
    (hk0 : k0 = k + (ε + c) - (ε + c) / 2 + ((ε + c) / 2 - min l0 l1) + 2) : NF.ugap F sg ha hb al ah bl bh ta tb A = cond (Nat.ble bh al) A
      (Acc.loop F sg (fun _ => t0 / 2) (fun _ => t1 / 2) (fun _ => 0) (fun _ => max t0 t1 / 2 + k0 + 1) (max ah bh / F.T - al / F.T) (al / F.T) (A.first F sg (al / F.T) t0 t1 k0)) := by
  unfold NF.ugap
  rw [← gapIn_loop]
  simp only [sub', add', mul', div', nmax_eq, nmin_eq]
  rw [← hp, ← hq, ← hv, hka, hkb, xb0', xb1', xa0', xa1', ← hP, ← hm, ← hc, ← hε, ← hk, ← hl0, ← hl1, ← ht0, ← ht1, ← hk0]

/-- the difference of two ends -/
theorem gap_lin {ha hb ka kb : ℕ} (ta tb : ℕ) (hka : endOK ha ka = true) (hkb : endOK hb kb = true) : ∃ α β : ℝ,
    (∀ x y p, (posE hb x y p + tb) - (posE ha x y p + ta) = (1 - p) * ((((endP hb kb).x0 + tb : ℕ) : ℝ) - ((endP ha ka).x0 + ta : ℕ)) +
      p * ((((endP hb kb).x1 + tb : ℕ) : ℝ) - ((endP ha ka).x1 + ta : ℕ)) + α * x + β * y) ∧
    |α| = (4096 * adist (fld hb 41) (fld ha 41) : ℕ) ∧ |β| = (4096 * adist (fld hb 69) (fld ha 69) : ℕ) ∧
    |((((endP hb kb).x1 + tb : ℕ) : ℝ) - ((endP ha ka).x1 + ta : ℕ)) - ((((endP hb kb).x0 + tb : ℕ) : ℝ) - ((endP ha ka).x0 + ta : ℕ))| =
      2 * (4096 * adist (fld hb 97) (fld ha 97) : ℕ) := by
  obtain ⟨αa, βa, posa, -⟩ := endP_spec hka
  obtain ⟨αb, βb, posb, -⟩ := endP_spec hkb
  generalize endP ha ka = ea at *
  generalize endP hb kb = eb at *
  refine ⟨4096 * ((fld hb 41 : ℝ) - fld ha 41), 4096 * ((fld hb 69 : ℝ) - fld ha 69), fun x y p => ?_, ?_, ?_, ?_⟩
  · have e1 := posa 0 0 p; have e2 := posb 0 0 p
    simp only [mul_zero, add_zero] at e1 e2
    have e3 : posE hb x y p - posE hb 0 0 p = 4096 * (((fld hb 41 : ℝ) - h0) * x + ((fld hb 69 : ℝ) - h0) * y) := by unfold posE; ring
    have e4 : posE ha x y p - posE ha 0 0 p = 4096 * (((fld ha 41 : ℝ) - h0) * x + ((fld ha 69 : ℝ) - h0) * y) := by unfold posE; ring
    push_cast; linear_combination e3 - e4 + e2 - e1
  · rw [abs_mul, ← adist_abs, abs_of_pos (by norm_num)]; push_cast; ring
  · rw [abs_mul, ← adist_abs, abs_of_pos (by norm_num)]; push_cast; ring
  · have e1 := posa 0 0 0; have e2 := posb 0 0 0; have e3 := posa 0 0 1; have e4 := posb 0 0 1
    have e5 : posE hb 0 0 1 - posE hb 0 0 0 = 8192 * ((fld hb 97 : ℝ) - h0) := by unfold posE; ring
    have e6 : posE ha 0 0 1 - posE ha 0 0 0 = 8192 * ((fld ha 97 : ℝ) - h0) := by unfold posE; ring
    have e : (((eb.x1 + tb : ℕ) : ℝ) - (ea.x1 + ta : ℕ)) - (((eb.x0 + tb : ℕ) : ℝ) - (ea.x0 + ta : ℕ)) = 8192 * ((fld hb 97 : ℝ) - fld ha 97) := by
      push_cast; linear_combination -e4 + e2 + e5 + e3 - e1 - e6
    rw [e, abs_mul, ← adist_abs, abs_of_pos (by norm_num)]; push_cast; ring

theorem gap_bd {xb0 xb1 ah bh p' q' v k P m c ε L0 L1 l0 l1 t0 t1 k0 : ℕ} (hP : P = max (max p' q') 1) (hm : m = min p' q') (c3 : c ≤ (m + 1) / 2) (c4 : ε ≤ (v + 1) / 2)
    (hah : ah ≤ 4 * 2 ^ 43) (hbh : bh ≤ 4 * 2 ^ 43) (b0 : xb0 ≤ bh) (b1 : xb1 ≤ bh) (bp : p' ≤ ah + bh) (bq : q' ≤ ah + bh) (bv : v ≤ ah + bh)
    (bk : k ≤ ah + bh) (B0 : L0 ≤ xb0 + P) (B1 : L1 ≤ xb1 + P) (hl0 : l0 = L0 + c) (hl1 : l1 = L1 + c)
    (ht0 : t0 = l0 - (ε + c) / 2) (ht1 : t1 = l1 - (ε + c) / 2) (hk0 : k0 = k + (ε + c) - (ε + c) / 2 + ((ε + c) / 2 - min l0 l1) + 2) :
    (t0 ≤ 2 ^ 48 ∧ t1 ≤ 2 ^ 48 ∧ k0 ≤ 2 ^ 48) ∧ t0 / 2 ≤ 2 ^ 48 ∧ t1 / 2 ≤ 2 ^ 48 ∧ max t0 t1 / 2 + k0 + 1 ≤ 2 ^ 48 := by
  have h1 : P ≤ ah + bh + 1 := by clear hk0 ht0 ht1; omega
  have h2 : m ≤ ah + bh := by clear hk0 ht0 ht1 hP h1; omega
  clear hP hm bp bq
  have h3 : l0 ≤ 2 ^ 47 + 2 := by clear hk0 ht0 ht1; omega
  have h4 : l1 ≤ 2 ^ 47 + 2 := by clear hk0 ht0 ht1; omega
  have h5 : (ε + c) / 2 ≤ 2 ^ 45 + 1 := by clear hk0 ht0 ht1; omega
  have h6 : k0 ≤ k + (ε + c) + 2 := by clear ht0 ht1; omega
  have h7 : t0 ≤ l0 ∧ t1 ≤ l1 := by clear hk0; constructor <;> omega
  clear hk0 ht0 ht1 hl0 hl1 B0 B1
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> omega

set_option maxHeartbeats 1000000 in
/-- the deposit of `[za, max za zb]` in terms of its numbers -/
theorem gap_core (hF : F.OK) {N : ℕ} {A : Acc} {a : ℝ → ℤ → ℝ} (h : Good F N A a) (sg : Bool) {xb0 xb1 xa0 xa1 al ah bh p' q' v k P m c ε : ℕ} {α β : ℝ}
    (hα : |α| = p') (hβ : |β| = q') (hv : |((xb1 : ℝ) - xa1) - ((xb0 : ℝ) - xa0)| = 2 * v) (hP : P = max (max p' q') 1) (hm : m = min p' q')
    (hc : c = min (cdiv m 2) (cdiv (m * m) (12 * P))) (hε : ε = min (cdiv v 2) (cdiv (v * v) (4 * P)))
    (hal : al ≤ ah) (hah : ah ≤ 4 * TU) (hbh : bh ≤ 4 * TU) (hsp : max ah bh ≤ al + TU) (b0 : xb0 ≤ bh) (b1 : xb1 ≤ bh) (bp : p' ≤ ah + bh) (bq : q' ≤ ah + bh) (bv : v ≤ ah + bh)
    (bk : k ≤ ah + bh)
    {φ : Ω → ℝ × ℝ} (hφ : MeasurePreserving φ μ U) {za zb : ℝ → Ω → ℝ} (hzm : ∀ p, Measurable (za p)) (hzm' : ∀ p, Measurable (zb p))
    (hz : ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ᵐ ω ∂μ, |F.T * zb p ω - F.T * za p ω - ((1 - p) * ((xb0 : ℝ) - xa0) + p * ((xb1 : ℝ) - xa1) + α * (φ ω).1 + β * (φ ω).2)| ≤ k ∧
      al ≤ F.T * za p ω ∧ F.T * za p ω ≤ ah ∧ F.T * zb p ω ≤ bh) {l0 l1 t0 t1 k0 : ℕ} (hl0 : l0 = law xb0 xa0 P + c) (hl1 : l1 = law xb1 xa1 P + c)
    (ht0 : t0 = l0 - (ε + c) / 2) (ht1 : t1 = l1 - (ε + c) / 2) (hk0 : k0 = k + (ε + c) - (ε + c) / 2 + ((ε + c) / 2 - min l0 l1) + 2) :
    Good F (N + (F.n + 2)) (Acc.loop F sg (fun _ => t0 / 2) (fun _ => t1 / 2) (fun _ => 0) (fun _ => max t0 t1 / 2 + k0 + 1) (max ah bh / F.T - al / F.T) (al / F.T)
      (A.first F sg (al / F.T) t0 t1 k0)) fun p i => a p i + sgn sg * (dg μ F.n (fun ω => max (za p ω) (zb p ω)) i - dg μ F.n (za p) i) := by
  have hT := hF.tile_pos
  have hT' : (0 : ℝ) < F.T := by exact_mod_cast hT
  have hTU : TU ≤ 2 ^ 43 := by norm_num [TU, NA, STEP]
  have hP0 : 0 < P := by omega
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP0
  have hP12 : 0 < 12 * P := by omega
  have hP4 : 0 < 4 * P := by omega
  have c1 : min ((m : ℝ) / 2) ((m : ℝ) ^ 2 / (12 * P)) ≤ c := by
    rw [hc, Nat.cast_min]
    exact min_le_min (by exact_mod_cast le_cdiv m two_pos) (by have := le_cdiv (m * m) hP12; push_cast at this; rwa [← pow_two] at this)
  have c2 : min ((v : ℝ) / 2) ((v : ℝ) ^ 2 / (4 * P)) ≤ ε := by
    rw [hε, Nat.cast_min]
    exact min_le_min (by exact_mod_cast le_cdiv v two_pos) (by have := le_cdiv (v * v) hP4; push_cast at this; rwa [← pow_two] at this)
  have c3 : c ≤ (m + 1) / 2 := hc ▸ min_le_left _ _
  have c4 : ε ≤ (v + 1) / 2 := hε ▸ min_le_left _ _
  have hPP : max |α| |β| = P ∨ α = 0 ∧ β = 0 ∧ (P : ℝ) = 1 := by
    rw [hα, hβ]
    by_cases h0 : p' = 0 ∧ q' = 0
    · refine Or.inr ⟨?_, ?_, ?_⟩
      · rw [h0.1] at hα; simpa using hα
      · rw [h0.2] at hβ; simpa using hβ
      · rw [hP, h0.1, h0.2]; norm_num
    · left; exact_mod_cast (by omega : max p' q' = P)
  have hmm : min |α| |β| = m := by rw [hα, hβ, hm]; exact_mod_cast rfl
  have B0 := law_le xb0 xa0 hP0
  have B1 := law_le xb1 xa1 hP0
  obtain ⟨⟨bt0, bt1, bk0⟩, bg⟩ := gap_bd hP hm c3 c4 (hah.trans (Nat.mul_le_mul_left 4 hTU)) (hbh.trans (Nat.mul_le_mul_left 4 hTU)) b0 b1 bp bq bv bk B0 B1 hl0 hl1 ht0 ht1 hk0
  clear bp bq hα hβ hP hm hc hε c3 c4 b0 b1 B0 B1 bk bv
  refine good_interval hF h sg (hal.trans (le_max_left _ _)) (max_le hah hbh) hsp bt0 bt1 bk0 (fun x _ => bg) hzm (fun p => (hzm p).max (hzm' p))
    (c1 := 0) (c2 := (max ah bh : ℕ) / F.T) fun p hpI => ?_
  have hzm := hzm p
  have hzm' := hzm' p
  have hzp := hz p hpI
  clear hz
  have mx : ∀ ω, F.T * max (za p ω) (zb p ω) = max (F.T * za p ω) (F.T * zb p ω) := fun ω => mul_max_of_nonneg _ _ hT'.le
  have g1 : (ah : ℝ) ≤ (max ah bh : ℕ) := by exact_mod_cast le_max_left _ _
  have g2 : (bh : ℝ) ≤ (max ah bh : ℕ) := by exact_mod_cast le_max_right _ _
  have d : ∀ ω, F.T * max (za p ω) (zb p ω) - F.T * za p ω = pp (F.T * zb p ω - F.T * za p ω) := fun ω => by
    rw [mx]; unfold pp; rw [← max_sub_sub_right, sub_self, max_comm]
  set W0 : ℝ := (xb0 : ℝ) - xa0 with hW0
  set W1 : ℝ := (xb1 : ℝ) - xa1 with hW1
  set W : ℝ := (1 - p) * W0 + p * W1 with hW
  have ae1 : ∀ᵐ ω ∂μ, 0 ≤ za p ω ∧ F.T * max (za p ω) (zb p ω) ≤ (max ah bh : ℕ) := hzp.mono fun ω ⟨_, h2, h3, h4⟩ => by
    refine ⟨?_, by rw [mx]; exact max_le (h3.trans g1) (h4.trans g2)⟩
    have : 0 ≤ F.T * za p ω := (Nat.cast_nonneg _).trans h2
    exact nonneg_of_mul_nonneg_right this hT'
  have iA : Integrable (fun ω => F.T * za p ω) μ := int_of_mem (hzm.const_mul _) (hzp.mono fun ω ⟨_, h2, h3, _⟩ => ⟨h2, h3⟩)
  have iB : Integrable (fun ω => F.T * max (za p ω) (zb p ω)) μ := int_of_mem ((hzm.max hzm').const_mul _) (a := 0) (ae1.mono fun ω ⟨h1, h2⟩ =>
    ⟨mul_nonneg hT'.le (h1.trans (le_max_left _ _)), h2⟩)
  have iZ : Integrable (fun y : ℝ × ℝ => pp (W + α * y.1 + β * y.2)) U := lin_int W α β
  have iZ' : Integrable (fun ω => pp (W + α * (φ ω).1 + β * (φ ω).2)) μ := hφ.integrable_comp_of_integrable iZ
  have hI : ∫ ω, pp (W + α * (φ ω).1 + β * (φ ω).2) ∂μ = ∫ y, pp (W + α * y.1 + β * y.2) ∂U := by
    rw [← hφ.map_eq, integral_map (f := fun y : ℝ × ℝ => pp (W + α * y.1 + β * y.2)) hφ.measurable.aemeasurable (continuous_pp.comp (by fun_prop)).aestronglyMeasurable]
  have iM := iB.sub iA
  simp only [Pi.sub_def] at iM
  have hJ : |∫ ω, (F.T * max (za p ω) (zb p ω) - F.T * za p ω) ∂μ - ∫ ω, pp (W + α * (φ ω).1 + β * (φ ω).2) ∂μ| ≤ k := by
    rw [← integral_sub iM iZ']
    exact int_abs (iM.sub iZ') (hzp.mono fun ω hω => by simp only [Pi.sub_apply]; rw [d]; exact (pp_lip _ _ hω.1).1)
  have ml := mean_law hP' hPP W
  rw [← hI, hmm] at ml
  have cl := lawR_chord hP' hpI W0 W1
  rw [← hW, ← sq_abs, hv, show (2 * (v : ℝ)) / 4 = v / 2 by ring, show (2 * (v : ℝ)) ^ 2 / (16 * P) = v ^ 2 / (4 * P) by field_simp; ring] at cl
  have a0 := law_real xb0 xa0 hP0
  have a1 := law_real xb1 xa1 hP0
  rw [← hW0] at a0; rw [← hW1] at a1
  obtain ⟨h', hh⟩ : ∃ h', h' = (ε + c) / 2 := ⟨_, rfl⟩
  obtain ⟨z, hzz⟩ : ∃ z, z = h' - min l0 l1 := ⟨_, rfl⟩
  have h4 : 2 * (h' : ℝ) ≤ c + ε := by exact_mod_cast (by omega : 2 * h' ≤ c + ε)
  have q0 : (law xb0 xa0 P : ℝ) + c - h' ≤ t0 ∧ (t0 : ℝ) ≤ law xb0 xa0 P + c - h' + z := by
    have e1 : (l0 : ℝ) = law xb0 xa0 P + c := by rw [hl0]; push_cast; ring
    have e2 : (l0 : ℝ) ≤ t0 + h' := by exact_mod_cast (by omega : l0 ≤ t0 + h')
    have e3 : (t0 : ℝ) + h' ≤ l0 + z := by exact_mod_cast (by omega : t0 + h' ≤ l0 + z)
    constructor <;> linarith
  have q1 : (law xb1 xa1 P : ℝ) + c - h' ≤ t1 ∧ (t1 : ℝ) ≤ law xb1 xa1 P + c - h' + z := by
    have e1 : (l1 : ℝ) = law xb1 xa1 P + c := by rw [hl1]; push_cast; ring
    have e2 : (l1 : ℝ) ≤ t1 + h' := by exact_mod_cast (by omega : l1 ≤ t1 + h')
    have e3 : (t1 : ℝ) + h' ≤ l1 + z := by exact_mod_cast (by omega : t1 + h' ≤ l1 + z)
    constructor <;> linarith
  have main := gap_arith hpI a0 a1 ⟨by linarith [ml.1, cl.2], by linarith [ml.2, cl.1]⟩ hJ (Nat.cast_nonneg c) (Nat.cast_nonneg ε) h4 (Nat.cast_nonneg z) q0 q1
  have hk : (k : ℝ) + (c + ε) - h' + z + 2 = k0 := by
    have : k + (c + ε) + z + 2 = k0 + h' := by omega
    have : (k : ℝ) + (c + ε) + z + 2 = k0 + h' := by exact_mod_cast this
    linarith
  rw [hk] at main
  refine ⟨?_, main, fun x _ => ?_⟩
  · filter_upwards [hzp, ae1] with ω h1 h2
    exact ⟨h2.1, le_max_left _ _, by rw [le_div_iff₀ hT', mul_comm]; exact h2.2, Or.inr ⟨h1.2.1, h2.2⟩⟩
  · have ia : Integrable (fun ω => pp (F.T * max (za p ω) (zb p ω) - (F.T * x : ℕ)) - pp (F.T * za p ω - (F.T * x : ℕ))) μ := (integrable_pp μ iB _).sub (integrable_pp μ iA _)
    have r1 := integral_nonneg (μ := μ) (f := fun ω => pp (F.T * max (za p ω) (zb p ω) - (F.T * x : ℕ)) - pp (F.T * za p ω - (F.T * x : ℕ))) fun ω =>
      sub_nonneg.2 (pp_mono (sub_le_sub_right (mul_le_mul_of_nonneg_left (le_max_left _ _) hT'.le) _))
    have r2 := integral_mono ia iM fun ω => by
      have h1 : F.T * za p ω ≤ F.T * max (za p ω) (zb p ω) := mul_le_mul_of_nonneg_left (le_max_left _ _) hT'.le
      beta_reduce
      generalize F.T * max (za p ω) (zb p ω) = X at *
      generalize F.T * za p ω = Y at *
      have h2 := pp_sub (X - (F.T * x : ℕ)); have h3 := pp_sub (Y - (F.T * x : ℕ))
      have h4 : pp (-(X - (F.T * x : ℕ))) ≤ pp (-(Y - (F.T * x : ℕ))) := pp_mono (by linarith)
      linarith
    beta_reduce at r1 r2
    generalize ∫ ω, (pp (F.T * max (za p ω) (zb p ω) - (F.T * x : ℕ)) - pp (F.T * za p ω - (F.T * x : ℕ))) ∂μ = J at *
    generalize ∫ ω, (F.T * max (za p ω) (zb p ω) - F.T * za p ω) ∂μ = M at *
    obtain ⟨p0, p1⟩ := hpI
    have p2 : 0 ≤ 1 - p := by linarith
    obtain ⟨y, hy⟩ : ∃ y, y = max t0 t1 / 2 := ⟨_, rfl⟩
    rw [← hy]
    have s0 : 2 * ((t0 / 2 : ℕ) : ℝ) ≤ t0 ∧ (t0 : ℝ) ≤ 2 * ((t0 / 2 : ℕ) : ℝ) + 1 ∧ ((t0 / 2 : ℕ) : ℝ) ≤ y :=
      ⟨by exact_mod_cast (by omega : 2 * (t0 / 2) ≤ t0), by exact_mod_cast (by omega : t0 ≤ 2 * (t0 / 2) + 1), by exact_mod_cast (by omega : t0 / 2 ≤ y)⟩
    have s1 : 2 * ((t1 / 2 : ℕ) : ℝ) ≤ t1 ∧ (t1 : ℝ) ≤ 2 * ((t1 / 2 : ℕ) : ℝ) + 1 ∧ ((t1 / 2 : ℕ) : ℝ) ≤ y :=
      ⟨by exact_mod_cast (by omega : 2 * (t1 / 2) ≤ t1), by exact_mod_cast (by omega : t1 ≤ 2 * (t1 / 2) + 1), by exact_mod_cast (by omega : t1 / 2 ≤ y)⟩
    generalize ((t0 / 2 : ℕ) : ℝ) = s at *
    generalize ((t1 / 2 : ℕ) : ℝ) = s' at *
    have u1 := mul_le_mul_of_nonneg_left s0.1 p2
    have u2 := mul_le_mul_of_nonneg_left s0.2.1 p2
    have u3 := mul_le_mul_of_nonneg_left s0.2.2 p2
    have u4 := mul_le_mul_of_nonneg_left s1.1 p0
    have u5 := mul_le_mul_of_nonneg_left s1.2.1 p0
    have u6 := mul_le_mul_of_nonneg_left s1.2.2 p0
    have main := abs_le.1 main
    have k9 : (0 : ℝ) ≤ k0 := Nat.cast_nonneg _
    push_cast
    constructor <;> rw [abs_le] <;> constructor <;> linarith
end SigmaFifteen.NF
