import Solutions.Sigma15.SxUnit6
/-!
# Up to 16384 tiles: the deposit of a tangent arc, end of the proof
Copy of `NumUnit7.lean` for the unit and the accumulators of `SxDef.lean`, made by `native/pairs/clone`.
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.NF
open SigmaFifteen.Num hiding sq
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs Rule

/-- moving the interval `[x - ρ, x + ρ]` changes its part after `0` by at most as much -/
theorem pp_shift {x y ρ k : ℝ} (hρ : 0 ≤ ρ) (h : |x - y| ≤ k) : |(pp (x + ρ) - pp (x - ρ)) - (pp (y + ρ) - pp (y - ρ))| ≤ k := by
  have h := abs_le.1 h
  unfold pp
  rcases max_cases (x + ρ) 0 with ⟨e1, h1⟩ | ⟨e1, h1⟩ <;> rcases max_cases (x - ρ) 0 with ⟨e2, h2⟩ | ⟨e2, h2⟩ <;> rcases max_cases (y + ρ) 0 with ⟨e3, h3⟩ | ⟨e3, h3⟩ <;>
    rcases max_cases (y - ρ) 0 with ⟨e4, h4⟩ | ⟨e4, h4⟩ <;> rw [e1, e2, e3, e4, abs_le] <;> constructor <;> linarith
/-- the part of the arc after `g`, from the part after the distance `|g - f|` from the center -/
theorem arc_part {c ρ k g : ℝ} {f : ℝ} (hρ : 0 ≤ ρ) (h : |c - f| ≤ k) :
    |(pp (c + ρ - g) - pp (c - ρ - g)) - (if f ≤ g then pp (ρ - |g - f|) else 2 * ρ - pp (ρ - |g - f|))| ≤ k := by
  have h1 := pp_shift (x := c - g) (y := f - g) (k := k) hρ (by rwa [sub_sub_sub_cancel_right])
  have e : pp (f - g + ρ) - pp (f - g - ρ) = if f ≤ g then pp (ρ - |g - f|) else 2 * ρ - pp (ρ - |g - f|) := by
    split_ifs with hc
    · rw [abs_of_nonneg (by linarith), pp_of_nonpos (by linarith : f - g - ρ ≤ 0), sub_zero]; congr 1; linarith
    · have hc := not_le.1 hc
      have h2 := pp_sub (f - g - ρ)
      rw [neg_sub] at h2
      rw [abs_of_neg (by linarith), pp_of_nonneg (by linarith : 0 ≤ f - g + ρ), show ρ - -(g - f) = ρ - (f - g) by ring]; linarith
  rw [← e, show c + ρ - g = c - g + ρ by ring, show c - ρ - g = c - g - ρ by ring]; exact h1

theorem utan_bd {df hm a c0 c T P : ℕ} (hT : T ≤ 2 ^ 43) (h : 2 * (df + hm + 1) ≤ T) (hP : 2 ^ 44 ≤ P) (ha : a ≤ hm) (h0 : c0 ≤ 10 * (hm + 1) + 4) (h1 : c ≤ 10 * (hm + 1) + 4) :
    hm + 1 ≤ 2 ^ 42 ∧ 2 * hm + 1 ≤ P ∧ 2 * (3 * a) ≤ 2 ^ 48 ∧ 2 * c0 ≤ 2 ^ 48 ∧ df + 2 * c0 + c ≤ 2 ^ 48 := by omega

variable {F : Fmt} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
set_option maxHeartbeats 1000000 in
/-- **A tangent arc**: `[c - √τ, c + √τ]`, or a point if `τ ≤ 0`. -/
theorem Good.utan (hF : F.OK) {N : ℕ} {A : Acc} {a : ℝ → ℤ → ℝ} (h : Good F N A a) (sg : Bool) {t : Tan} {r : Rts} (hr : rtsOK t r = true) (hP : 1 ≤ t.P)
    (h0 : t.df + r.hm + 1 ≤ t.fc) (hhi : t.fc + t.df + r.hm + 1 ≤ 4 * TU) (hsp : 2 * (t.df + r.hm + 1) ≤ TU) (hv : adist t.m0 t.m1 = 2 * t.v)
    {φ : Ω → ℝ × ℝ} (hφ : MeasurePreserving φ μ U) {u : ℝ → ℝ → ℝ} (hu : IsCoord u) {s e : ℝ → Ω → ℝ} (hsm : ∀ p, Measurable (s p)) (hem : ∀ p, Measurable (e p))
    (hp : ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ᵐ ω ∂μ, 0 ≤ s p ω ∧ e p ω ≤ 4 * F.n ∧ ∃ c τ : ℝ, |c - t.fc| ≤ t.df ∧
      |τ - ((1 - p) * t.m0 + p * t.m1 - t.o + t.P * u (φ ω).1 (φ ω).2)| ≤ t.e ∧ ((τ ≤ 0 ∧ s p ω = e p ω) ∨ (0 ≤ τ ∧ s p ω * F.T = c - √τ ∧ e p ω * F.T = c + √τ))) :
    Good F (N + (F.n + 2)) (utan F sg t r A) fun p i => a p i + sgn sg * (dg μ F.n (e p) i - dg μ F.n (s p) i) := by
  have hT := hF.tile_pos
  have hT' : (0 : ℝ) < F.T := by exact_mod_cast hT
  have hTU : TU ≤ 2 ^ 43 := by norm_num [TU, NA, STEP]
  have hTU0 : 0 < TU := by norm_num [TU, NA, STEP]
  obtain ⟨⟨-, -, -, -, hm, -⟩, ⟨k1, k2, k3, k4⟩, tw⟩ := rtsOK_spec hr
  have hP' : (0 : ℝ) < t.P := by exact_mod_cast hP
  -- the root is at most `hm + 1`
  have root : ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ᵐ ω ∂μ, ∀ τ : ℝ, |τ - ((1 - p) * t.m0 + p * t.m1 - t.o + t.P * u (φ ω).1 (φ ω).2)| ≤ t.e → √τ ≤ r.hm + 1 := fun p hpI => by
    have ae2 : ∀ᵐ ω ∂μ, |(φ ω).1| ≤ 1 ∧ |(φ ω).2| ≤ 1 := hφ.quasiMeasurePreserving.ae ae_U
    refine ae2.mono fun ω ⟨h1, h2⟩ τ h3 => (Real.sqrt_le_sqrt ?_).trans hm
    have h1 := abs_le.1 h1; have h2 := abs_le.1 h2; have h3 := abs_le.1 h3
    have h4 : u (φ ω).1 (φ ω).2 ≤ 1 := by rcases hu with rfl | rfl | rfl | rfl <;> dsimp only <;> linarith
    have h5 := mul_le_mul_of_nonneg_left h4 hP'.le
    have h6 := mul_le_mul_of_nonneg_left (le_max_left (t.m0 : ℝ) t.m1) (by linarith [hpI.2] : 0 ≤ 1 - p)
    have h7 := mul_le_mul_of_nonneg_left (le_max_right (t.m0 : ℝ) t.m1) hpI.1
    linarith
  have c1 : ((t.fc - t.df - r.hm - 1 : ℕ) : ℝ) = t.fc - t.df - r.hm - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  have c2 : ((t.fc - t.df : ℕ) : ℝ) = t.fc - t.df := Nat.cast_sub (by omega)
  unfold NF.utan
  obtain hg | hg : (Nat.ble (1 <<' 44) t.P && Nat.ble t.v (4 *' t.P) && Nat.ble t.e (16 *' t.P)) = true ∨
    (Nat.ble (1 <<' 44) t.P && Nat.ble t.v (4 *' t.P) && Nat.ble t.e (16 *' t.P)) = false := by
      cases (Nat.ble (1 <<' 44) t.P && Nat.ble t.v (4 *' t.P) && Nat.ble t.e (16 *' t.P)) <;> simp
  swap
  · -- only the ranges
    rw [hg, cond_false]
    simp only [sub', add']
    refine h.ucrude hF sg (by omega) (by omega) (by omega) hhi (by omega) hsm hem fun p hpI => ?_
    filter_upwards [hp p hpI, root p hpI] with ω ⟨h1, h2, c, τ, h3, h4, h5⟩ h6
    have h6 := h6 τ h4
    have h3 := abs_le.1 h3
    have h7 := Real.sqrt_nonneg τ
    rcases h5 with ⟨-, h5⟩ | ⟨-, h5, h8⟩
    · exact ⟨h1, h2, h5.le, Or.inl ⟨h5, by omega⟩⟩
    · refine ⟨h1, h2, le_of_mul_le_mul_right (by linarith) hT', Or.inr ⟨?_, ?_, ?_, ?_⟩⟩
      · rw [div_le_iff₀ hT', c1]; linarith
      · rw [le_div_iff₀ hT']; push_cast; linarith
      · rw [div_le_iff₀ hT', c2]; linarith
      · rw [le_div_iff₀ hT']; push_cast; linarith
  rw [hg, cond_true]
  simp only [Bool.and_eq_true] at hg
  have g1 : 2 ^ 44 ≤ t.P := by have := Nat.le_of_ble_eq_true hg.1.1; simpa only [shl', one_mul] using this
  have g2 : t.v ≤ 4 * t.P := Nat.le_of_ble_eq_true hg.1.2
  have g3 : t.e ≤ 16 * t.P := Nat.le_of_ble_eq_true hg.2
  have hH : r.hm + 1 ≤ 2 ^ 42 := by omega
  have tb : ∀ d, tch t.P t.v t.e r d ≤ 10 * (r.hm + 1) + 4 := fun d => tch_bd g1 g2 g3 hH k3 k4 (k1.trans k3) (k2.trans k4)
  have bd0 := fun d => utan_bd hTU hsp g1 k3 (tb 0) (tb d)
  have bd1 := fun d => utan_bd hTU hsp g1 k4 (tb 0) (tb d)
  have tw := tw (bd0 0).2.1
  have an0 : ∀ d, tw0 t.P r d ≤ tw0 t.P r 0 := fun d => fd_anti k1
  have an1 : ∀ d, tw1 t.P r d ≤ tw1 t.P r 0 := fun d => fd_anti k2
  simp only [sub', add', mul', div', tanIn_loop]
  have mean := fun (p : ℝ) (hpI : p ∈ Set.Icc (0 : ℝ) 1) (ρ : Ω → ℝ) hρ hτ (d : ℕ) => tan_mean (μ := μ) hr hP hv hφ hu hpI (ρ := ρ) hρ hτ d
  generalize hW0 : tw0 t.P r = W0 at *
  generalize hW1 : tw1 t.P r = W1 at *
  generalize hCH : tch t.P t.v t.e r = CH at *
  have cW : ∀ (x : ℕ) (W : ℕ → ℕ), (∀ d, W d ≤ W 0) → ((cond (Nat.ble t.fc x) (W (adist x t.fc)) (2 * W 0 - W (adist x t.fc)) : ℕ) : ℝ) =
      if t.fc ≤ x then (W (adist x t.fc) : ℝ) else 2 * W 0 - W (adist x t.fc) := fun x W hW => by
    split_ifs with hc
    · rw [Nat.ble_eq_true_of_le hc, cond_true]
    · rw [Bool.eq_false_iff.2 fun h => hc (Nat.le_of_ble_eq_true h), cond_false, Nat.cast_sub (by have := hW (adist x t.fc); omega)]; push_cast; rfl
  have cB : ∀ (x : ℕ) (W : ℕ → ℕ), (∀ d, W d ≤ W 0) → 2 * W 0 ≤ 2 ^ 48 → cond (Nat.ble t.fc x) (W (adist x t.fc)) (2 * W 0 - W (adist x t.fc)) ≤ 2 ^ 48 := fun x W hW hB => by
    have := hW (adist x t.fc)
    cases Nat.ble t.fc x <;> simp only [cond_true, cond_false] <;> omega
  have cK : ∀ x : ℕ, cond (Nat.ble t.fc x) t.df (t.df + 2 * CH 0) + CH (adist x t.fc) ≤ 2 ^ 48 := fun x => by
    have := (bd0 (adist x t.fc)).2.2.2.2
    cases Nat.ble t.fc x <;> simp only [cond_true, cond_false] <;> omega
  have B0 : 2 * W0 0 ≤ 2 ^ 48 := (Nat.mul_le_mul_left 2 (tw 0).1).trans (bd0 0).2.2.1
  have B1 : 2 * W1 0 ≤ 2 ^ 48 := (Nat.mul_le_mul_left 2 (tw 0).2).trans (bd1 0).2.2.1
  refine good_interval1 hF h sg (lo := t.fc - t.df - r.hm - 1) (hi := t.fc + t.df + r.hm + 1) (by omega) hhi (by omega) B0 B1 (bd0 0).2.2.2.1
    (fun x _ => ⟨cB _ W0 an0 B0, cB _ W1 an1 B1, cK _⟩) hsm hem (c1 := 0) (c2 := 4 * F.n) fun p hpI => ?_
  have hsm := hsm p; have hem := hem p; have hp := hp p hpI; have root := root p hpI
  have se : ∀ᵐ ω ∂μ, s p ω ≤ e p ω := hp.mono fun ω ⟨_, _, c, τ, _, _, h5⟩ => by
    rcases h5 with ⟨-, h5⟩ | ⟨-, h5, h8⟩
    · exact h5.le
    · exact le_of_mul_le_mul_right (by linarith [Real.sqrt_nonneg τ]) hT'
  have is : Integrable (s p) μ := int_of_mem hsm (a := 0) (b := 4 * F.n) (by filter_upwards [hp, se] with ω h1 h2; exact ⟨h1.1, h2.trans h1.2.1⟩)
  have ie : Integrable (e p) μ := int_of_mem hem (a := 0) (b := 4 * F.n) (by filter_upwards [hp, se] with ω h1 h2; exact ⟨h1.1.trans h2, h1.2.1⟩)
  have is' : Integrable (fun ω => F.T * s p ω) μ := is.const_mul _
  have ie' : Integrable (fun ω => F.T * e p ω) μ := ie.const_mul _
  -- half the length
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Ω → ℝ, ρ = fun ω => (F.T * e p ω - F.T * s p ω) / 2 := ⟨_, rfl⟩
  have iρ : Integrable ρ μ := by rw [hρ]; exact (ie'.sub is').div_const 2
  have key : ∀ᵐ ω ∂μ, ∃ τ : ℝ, ρ ω = √τ ∧ |τ - ((1 - p) * t.m0 + p * t.m1 - t.o + t.P * u (φ ω).1 (φ ω).2)| ≤ t.e := hp.mono fun ω ⟨_, _, c, τ, _, h4, h5⟩ => by
    refine ⟨τ, ?_, h4⟩
    simp only [hρ]
    rcases h5 with ⟨h6, h5⟩ | ⟨-, h5, h8⟩
    · rw [h5, Real.sqrt_eq_zero_of_nonpos h6]; ring
    · rw [mul_comm _ (e p ω), mul_comm _ (s p ω), h5, h8]; ring
  have M := mean p hpI ρ iρ key
  have ρ0 : ∀ᵐ ω ∂μ, 0 ≤ ρ ω := key.mono fun ω ⟨τ, h1, _⟩ => h1 ▸ Real.sqrt_nonneg τ
  have len : ∫ ω, (F.T * e p ω - F.T * s p ω) ∂μ = 2 * ∫ ω, pp (ρ ω - (0 : ℕ)) ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ρ0.mono fun ω hω => ?_)
    beta_reduce; rw [Nat.cast_zero, sub_zero, pp_of_nonneg hω, hρ]; ring
  have X0 := abs_le.1 (M 0)
  refine ⟨?_, ?_, fun x _ => ?_⟩
  · filter_upwards [hp, se, root] with ω ⟨h1, h2, c, τ, h3, h4, h5⟩ h6 h7
    refine ⟨h1, h6, h2, ?_⟩
    have h7 := h7 τ h4
    have h3 := abs_le.1 h3
    rcases h5 with ⟨-, h5⟩ | ⟨-, h5, h8⟩
    · exact Or.inl h5
    · right
      rw [mul_comm _ (e p ω), mul_comm _ (s p ω), h5, h8, c1]; push_cast; constructor <;> linarith
  · rw [len, abs_le]
    generalize ∫ ω, pp (ρ ω - (0 : ℕ)) ∂μ = I0 at *
    push_cast; constructor <;> linarith
  · rw [cW _ W0 an0, cW _ W1 an1]
    generalize F.T * x = g at *
    obtain ⟨d, hd⟩ : ∃ d, d = adist g t.fc := ⟨_, rfl⟩
    have hdR : (d : ℝ) = |(g : ℝ) - t.fc| := by rw [hd, adist_abs]
    rw [← hd]
    have iJ : Integrable (fun ω => pp (F.T * e p ω - g) - pp (F.T * s p ω - g)) μ := (integrable_pp μ ie' _).sub (integrable_pp μ is' _)
    have iR : Integrable (fun ω => pp (ρ ω - d)) μ := integrable_pp μ iρ _
    have iR0 : Integrable (fun ω => pp (ρ ω - (0 : ℕ))) μ := integrable_pp μ iρ _
    have pt : ∀ᵐ ω ∂μ, |(pp (F.T * e p ω - g) - pp (F.T * s p ω - g)) - (if t.fc ≤ g then pp (ρ ω - d) else 2 * pp (ρ ω - (0 : ℕ)) - pp (ρ ω - d))| ≤ t.df := by
      filter_upwards [hp, ρ0] with ω ⟨_, _, c, τ, h3, _, h5⟩ h0
      rw [Nat.cast_zero, sub_zero, pp_of_nonneg h0]
      rcases h5 with ⟨h6, h5⟩ | ⟨-, h5, h8⟩
      · have : ρ ω = 0 := by rw [hρ]; simp only [h5]; ring
        rw [h5, this, zero_sub, pp_of_nonpos (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)] : -(d : ℝ) ≤ 0)]; simp
      · have e1 : F.T * e p ω = c + ρ ω := by rw [hρ]; simp only [mul_comm _ (e p ω), mul_comm _ (s p ω), h5, h8]; ring
        have e2 : F.T * s p ω = c - ρ ω := by rw [hρ]; simp only [mul_comm _ (e p ω), mul_comm _ (s p ω), h5, h8]; ring
        have := arc_part (g := (g : ℝ)) h0 h3
        rw [e1, e2, hdR]
        simpa only [Nat.cast_le] using this
    have X1 := abs_le.1 (M d)
    by_cases hc : t.fc ≤ g
    · simp only [if_pos hc] at pt ⊢
      have h1 := int_abs (iJ.sub iR) pt
      simp only [Pi.sub_apply] at h1
      rw [integral_sub iJ iR] at h1
      have h1 := abs_le.1 h1
      generalize ∫ ω, pp (ρ ω - (0 : ℕ)) ∂μ = I0 at *
      rw [Nat.ble_eq_true_of_le hc, cond_true]
      push_cast
      rw [abs_le]; constructor <;> linarith
    · simp only [if_neg hc] at pt ⊢
      have iR1 : Integrable (fun ω => 2 * pp (ρ ω - (0 : ℕ)) - pp (ρ ω - d)) μ := (iR0.const_mul 2).sub iR
      have h1 := int_abs (iJ.sub iR1) pt
      simp only [Pi.sub_apply] at h1
      rw [integral_sub iJ iR1, integral_sub (iR0.const_mul 2) iR, integral_const_mul] at h1
      have h1 := abs_le.1 h1
      generalize ∫ ω, pp (ρ ω - (0 : ℕ)) ∂μ = I0 at *
      rw [Bool.eq_false_iff.2 fun h => hc (Nat.le_of_ble_eq_true h), cond_false]
      push_cast
      rw [abs_le]; constructor <;> linarith
end SigmaFifteen.NF
