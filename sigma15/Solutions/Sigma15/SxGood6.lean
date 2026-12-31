import Solutions.Sigma15.SxGood5
/-!
# Up to 16384 tiles: the deposits of a crude interval
Copy of `NumGood6.lean` for the unit and the accumulators of `SxDef.lean`, made by `native/pairs/clone`.
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.NF
open SigmaFifteen.Num hiding sq
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs Rule

variable {F : Fmt}
theorem cast_tsub (a b : ℕ) : ((a - b : ℕ) : ℝ) = pp ((a : ℝ) - b) := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h, pp_of_nonneg (sub_nonneg.2 (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h, pp_of_nonpos (sub_nonpos.2 (by exact_mod_cast h))]; simp
theorem pp_sub (u : ℝ) : pp u - pp (-u) = u := by
  rcases le_total 0 u with h | h
  · rw [pp_of_nonneg h, pp_of_nonpos (by linarith)]; ring
  · rw [pp_of_nonpos h, pp_of_nonneg (by linarith)]; ring

/-- the parts of an interval `[a, b]` after and before `g` lie between the extremes -/
theorem seg_mem {sl sh el eh : ℕ} {a b : ℝ} (h : a ≤ b ∧ ((a = b ∧ el ≤ sh) ∨ (sl ≤ a ∧ a ≤ sh ∧ el ≤ b ∧ b ≤ eh))) (g : ℕ) :
    ((seg sh el g : ℝ) ≤ pp (b - g) - pp (a - g) ∧ pp (b - g) - pp (a - g) ≤ seg sl eh g) ∧
      ((segB sh el g : ℝ) ≤ (b - a) - (pp (b - g) - pp (a - g)) ∧ (b - a) - (pp (b - g) - pp (a - g)) ≤ segB sl eh g) ∧
      ((el - sh : ℕ) : ℝ) ≤ b - a ∧ b - a ≤ (eh - sl : ℕ) := by
  obtain ⟨hab, h⟩ := h
  have e : (b - a) - (pp (b - g) - pp (a - g)) = pp (g - a) - pp (g - b) := by
    have h1 := pp_sub (b - g); have h2 := pp_sub (a - g)
    rw [neg_sub] at h1 h2; linarith
  have m1 : pp (a - g) ≤ pp (b - g) := pp_mono (by linarith)
  have m2 : pp (g - b) ≤ pp (g - a) := pp_mono (by linarith)
  rw [e]
  simp only [seg, segB, sub', cast_tsub]
  have L : ∀ {x y : ℝ}, x ≤ y → 0 ≤ y → pp x ≤ y := fun h1 h2 => max_le h1 h2
  have R : ∀ {x y : ℝ}, x ≤ y → x ≤ pp y := fun h1 => h1.trans (le_pp _)
  rcases h with ⟨rfl, h⟩ | ⟨h1, h2, h3, h4⟩
  · have h : (el : ℝ) ≤ sh := by exact_mod_cast h
    have a1 : pp ((el : ℝ) - g) ≤ pp ((sh : ℝ) - g) := pp_mono (by linarith)
    have a2 : pp ((g : ℝ) - sh) ≤ pp ((g : ℝ) - el) := pp_mono (by linarith)
    simp only [sub_self]
    exact ⟨⟨L (by linarith) le_rfl, pp_nonneg _⟩, ⟨L (by linarith) le_rfl, pp_nonneg _⟩, L (by linarith) le_rfl, pp_nonneg _⟩
  · have a1 : pp ((el : ℝ) - g) ≤ pp (b - g) := pp_mono (by linarith)
    have a2 : pp (a - g) ≤ pp ((sh : ℝ) - g) := pp_mono (by linarith)
    have a3 : pp (b - g) ≤ pp ((eh : ℝ) - g) := pp_mono (by linarith)
    have a4 : pp ((sl : ℝ) - g) ≤ pp (a - g) := pp_mono (by linarith)
    have b1 : pp ((g : ℝ) - eh) ≤ pp (g - b) := pp_mono (by linarith)
    have b2 : pp (g - a) ≤ pp ((g : ℝ) - sl) := pp_mono (by linarith)
    have b3 : pp (g - b) ≤ pp ((g : ℝ) - el) := pp_mono (by linarith)
    have b4 : pp ((g : ℝ) - sh) ≤ pp (g - a) := pp_mono (by linarith)
    exact ⟨⟨L (by linarith) (by linarith), R (by linarith)⟩, ⟨L (by linarith) (by linarith), R (by linarith)⟩, L (by linarith) (by linarith), R (by linarith)⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
/-- **An interval of which only ranges of the ends are known**; it may be empty (a point). -/
theorem Good.ucrude (hF : F.OK) {N : ℕ} {A : Acc} {a : ℝ → ℤ → ℝ} (h : Good F N A a) (sg : Bool) {sl sh el eh : ℕ} (hs : sl ≤ sh) (he : el ≤ eh) (hse : sl < eh)
    (hhi : eh ≤ 4 * TU) (hsp : eh ≤ sl + TU) {s e : ℝ → Ω → ℝ} (hsm : ∀ p, Measurable (s p)) (hem : ∀ p, Measurable (e p))
    (hp : ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ᵐ ω ∂μ, 0 ≤ s p ω ∧ e p ω ≤ 4 * F.n ∧ s p ω ≤ e p ω ∧ ((s p ω = e p ω ∧ el ≤ sh) ∨
      ((sl : ℝ) / F.T ≤ s p ω ∧ s p ω ≤ (sh : ℝ) / F.T ∧ (el : ℝ) / F.T ≤ e p ω ∧ e p ω ≤ (eh : ℝ) / F.T))) :
    Good F (N + (F.n + 2)) (ucrude F sg sl sh el eh A) fun p i => a p i + sgn sg * (dg μ F.n (e p) i - dg μ F.n (s p) i) := by
  have hT := hF.tile_pos
  have hT' : (0 : ℝ) < F.T := by exact_mod_cast hT
  obtain ⟨d1, d2, d3, d4⟩ := tiles hF hse.le hhi hsp
  have hTU : TU ≤ 2 ^ 43 := by norm_num [TU, NA, STEP]
  obtain ⟨t, ht⟩ : ∃ t, t = ((eh - sl) + (el - sh)) / 2 := ⟨_, rfl⟩
  have hdef : NF.ucrude F sg sl sh el eh A = A.add (Acc.loop F sg (fun x => crN sl sh el eh (F.T * x)) (fun x => crN sl sh el eh (F.T * x)) (fun _ => 0)
      (fun x => crK sl sh el eh t (F.T * x)) (eh / F.T - sl / F.T) (sl / F.T) (Acc.zero.start F sg false (sl / F.T) t t ((eh - sl) - t))) := by
    rw [← loop_add, ← crudeIn_loop, ht]
    simp only [NF.ucrude, add', sub', div']; rfl
  rw [hdef]
  have hseg : ∀ g, seg sl eh g ≤ eh - sl ∧ seg sh el g ≤ el - sh ∧ segB sl eh g ≤ g := fun g => by simp only [seg, segB, sub']; omega
  have main := h.add (good_tails (F := F) hF sg false (i0 := sl / F.T) (m := eh / F.T - sl / F.T) (t0 := t) (t1 := t) (k0 := (eh - sl) - t)
    (g0 := fun x => crN sl sh el eh (F.T * x)) (g1 := fun x => crN sl sh el eh (F.T * x)) (h := fun _ => 0) (κ := fun x => crK sl sh el eh t (F.T * x))
    (D := fun p i => dgt μ (e p) i - dgt μ (s p) i) (T := fun p x => ∫ ω, (pp (F.T * e p ω - F.T * x) - pp (F.T * s p ω - F.T * x)) ∂μ) d2 (d3.trans_le d4)
    (by omega) (by omega) (by omega) (fun x _ hx => ?_) fun p hpI => ?_)
  · refine (main.mono (N' := N + (F.n + 2)) (by omega)) |> fun h => ?_
    convert h using 3 with p i
    simp only [dg, Bool.false_eq_true, if_false, turns_sub]; ring
  · have h1 : F.T * x ≤ eh := by
      calc _ ≤ F.T * (eh / F.T) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ _ := Nat.mul_div_le _ _
    obtain ⟨a1, a2, a3⟩ := hseg (F.T * x)
    simp only [crK, crN]
    generalize seg sl eh (F.T * x) = y1 at *
    generalize seg sh el (F.T * x) = y2 at *
    generalize segB sl eh (F.T * x) = y3 at *
    generalize segB sh el (F.T * x) = y4 at *
    generalize F.T * x = y5 at *
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  have hem := hem p
  have hsm := hsm p
  have ae1 : ∀ᵐ ω ∂μ, F.T * s p ω ≤ F.T * e p ω ∧ ((F.T * s p ω = F.T * e p ω ∧ el ≤ sh) ∨
      (sl ≤ F.T * s p ω ∧ F.T * s p ω ≤ sh ∧ el ≤ F.T * e p ω ∧ F.T * e p ω ≤ eh)) := (hp p hpI).mono fun ω ⟨_, _, h3, h4⟩ => by
    refine ⟨mul_le_mul_of_nonneg_left h3 hT'.le, ?_⟩
    rcases h4 with ⟨h4, h5⟩ | ⟨h4, h5, h6, h7⟩
    · exact Or.inl ⟨by rw [h4], h5⟩
    · rw [div_le_iff₀ hT'] at h4 h6
      rw [le_div_iff₀ hT'] at h5 h7
      refine Or.inr ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have is : Integrable (s p) μ := int_of_mem hsm ((hp p hpI).mono fun ω ⟨h1, h2, h3, _⟩ => ⟨h1, h3.trans h2⟩)
  have ie : Integrable (e p) μ := int_of_mem hem ((hp p hpI).mono fun ω ⟨h1, h2, h3, _⟩ => ⟨h1.trans h3, h2⟩)
  have is' : Integrable (fun ω => F.T * s p ω) μ := is.const_mul _
  have ie' : Integrable (fun ω => F.T * e p ω) μ := ie.const_mul _
  have iD : Integrable (fun ω => F.T * e p ω - F.T * s p ω) μ := ie'.sub is'
  have iT : ∀ x : ℝ, Integrable (fun ω => pp (F.T * e p ω - x) - pp (F.T * s p ω - x)) μ := fun x => (integrable_pp μ ie' x).sub (integrable_pp μ is' x)
  have tail : ∀ x : ℝ, ∫ ω, (pp (F.T * e p ω - F.T * x) - pp (F.T * s p ω - F.T * x)) ∂μ = F.T * ∫ ω, pp (e p ω - x) ∂μ - F.T * ∫ ω, pp (s p ω - x) ∂μ := fun x => by
    rw [integral_sub (integrable_pp μ ie' _) (integrable_pp μ is' _), ← integral_const_mul, ← integral_const_mul]
    congr 1 <;> (congr 1; ext ω; rw [pp_scale hT', mul_sub])
  have tot := int_mem iD (ae1.mono fun ω hω => (seg_mem hω 0).2.2)
  have t1 : (t : ℝ) ≤ (eh - sl : ℕ) := by exact_mod_cast (by omega : t ≤ eh - sl)
  have t2 : ((eh - sl : ℕ) : ℝ) + (el - sh : ℕ) ≤ 2 * t + 1 ∧ 2 * (t : ℝ) ≤ (eh - sl : ℕ) + (el - sh : ℕ) := by
    constructor
    · exact_mod_cast (by omega : (eh - sl) + (el - sh) ≤ 2 * t + 1)
    · exact_mod_cast (by omega : 2 * t ≤ (eh - sl) + (el - sh))
  refine ⟨fun i => ?_, fun x hx => ?_, ∫ ω, (F.T * e p ω - F.T * s p ω) ∂μ - t, ?_, fun x hx => ?_, fun x hx hx' => ?_⟩
  · rw [tail, tail, dgt_tail hF ie, dgt_tail hF is]; ring
  · have hx1 : (eh : ℝ) ≤ F.T * x := by
      have h1 : ((eh / F.T : ℕ) : ℤ) + 1 ≤ x := by rw [← d3]; push_cast; push_cast at hx; omega
      have h2 := (Nat.lt_mul_div_succ eh hT).le
      have h3 : ((eh / F.T : ℕ) : ℝ) + 1 ≤ x := by have := (Int.cast_le (R := ℝ)).2 h1; push_cast at this ⊢; exact this
      calc (eh : ℝ) ≤ F.T * (((eh / F.T : ℕ) : ℝ) + 1) := by exact_mod_cast h2
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 hT'.le
    rw [integral_congr_ae (g := fun _ => 0) (ae1.mono fun ω hω => ?_)]
    · simp
    · rcases hω with ⟨h1, ⟨h2, -⟩ | ⟨-, -, -, h2⟩⟩
      · beta_reduce; rw [h2, sub_self]
      · beta_reduce; rw [pp_of_nonpos (by linarith), pp_of_nonpos (by linarith), sub_self]
  · rw [abs_le, Nat.cast_sub (by exact_mod_cast t1)]; constructor <;> linarith [tot.1, tot.2]
  · have hx0 : (x : ℝ) ≤ ((sl / F.T : ℕ) : ℝ) := by have := (Int.cast_le (R := ℝ)).2 hx; rwa [Int.cast_natCast] at this
    have hx1 : F.T * (x : ℝ) ≤ sl := by
      calc F.T * (x : ℝ) ≤ F.T * ((sl / F.T : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hx0 hT'.le
        _ ≤ _ := by rw [mul_comm]; exact_mod_cast d1
    rw [integral_congr_ae (g := fun ω => F.T * e p ω - F.T * s p ω) (ae1.mono fun ω hω => ?_)]
    · simp only [Bool.false_eq_true, if_false]; ring
    · rcases hω with ⟨h1, ⟨h2, -⟩ | ⟨h2, -⟩⟩
      · beta_reduce; rw [h2, sub_self, sub_self]
      · beta_reduce; rw [pp_of_nonneg (by linarith), pp_of_nonneg (by linarith)]; ring
  · obtain ⟨g, hg⟩ : ∃ g, g = F.T * x := ⟨_, rfl⟩
    have hg' : (F.T : ℝ) * ((x : ℕ) : ℝ) = g := by rw [hg]; push_cast; rfl
    rw [hg', ← hg]
    have b1 := int_mem (iT g) (ae1.mono fun ω hω => (seg_mem hω g).1)
    have b2 := int_mem (iD.sub (iT g)) (ae1.mono fun ω hω => (seg_mem hω g).2.1)
    simp only [Pi.sub_apply] at b2
    rw [integral_sub iD (iT g)] at b2
    obtain ⟨a1, a2, -⟩ := hseg g
    generalize ∫ ω, (pp (F.T * e p ω - g) - pp (F.T * s p ω - g)) ∂μ = J at *
    generalize ∫ ω, (F.T * e p ω - F.T * s p ω) ∂μ = V at *
    obtain ⟨n, hn⟩ : ∃ n, n = crN sl sh el eh g := ⟨_, rfl⟩
    have hn' : n = (seg sl eh g + seg sh el g) / 2 := hn
    have hK : crK sl sh el eh t g = max (seg sl eh g - n) (max (segB sl eh g - (t - n)) ((t - n) - segB sh el g)) := by rw [hn]; rfl
    rw [← hn, hK]
    have c1 : n ≤ t := by omega
    have c2 : 2 * (n : ℝ) ≤ seg sl eh g + seg sh el g := by exact_mod_cast (by omega : 2 * n ≤ seg sl eh g + seg sh el g)
    have k1 : ((seg sl eh g : ℕ) : ℝ) - n ≤ (seg sl eh g - n : ℕ) := by rw [cast_tsub]; exact le_pp _
    have k2 : ((segB sl eh g : ℕ) : ℝ) - (t - n) ≤ (segB sl eh g - (t - n) : ℕ) := by rw [cast_tsub, Nat.cast_sub c1]; exact le_pp _
    have k3 : ((t : ℝ) - n) - segB sh el g ≤ ((t - n) - segB sh el g : ℕ) := by rw [cast_tsub, Nat.cast_sub c1]; exact le_pp _
    rw [Nat.cast_max, Nat.cast_max]
    have m1 := le_max_left ((seg sl eh g - n : ℕ) : ℝ) (max ((segB sl eh g - (t - n) : ℕ) : ℝ) (((t - n) - segB sh el g : ℕ) : ℝ))
    have m2 := (le_max_left _ _).trans (le_max_right ((seg sl eh g - n : ℕ) : ℝ) (max ((segB sl eh g - (t - n) : ℕ) : ℝ) (((t - n) - segB sh el g : ℕ) : ℝ)))
    have m3 := (le_max_right _ _).trans (le_max_right ((seg sl eh g - n : ℕ) : ℝ) (max ((segB sl eh g - (t - n) : ℕ) : ℝ) (((t - n) - segB sh el g : ℕ) : ℝ)))
    rw [Nat.cast_zero, sub_zero, show (1 - p) * (n : ℝ) + p * n = n by ring]
    constructor <;> rw [abs_le] <;> constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
end SigmaFifteen.NF
