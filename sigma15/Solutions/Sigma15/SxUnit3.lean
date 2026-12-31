import Solutions.Sigma15.SxUnit2
/-!
# Up to 16384 tiles: a gap or a small lens
Copy of `NumUnit3.lean` for the unit and the accumulators of `SxDef.lean`, made by `native/pairs/clone`.
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.NF
open SigmaFifteen.Num hiding sq
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs Rule

variable {F : Fmt} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem gap_bp {p d a b P Q ha hb ta tb : ℕ} (h : p = 4096 * d) (t : d ≤ b + a) (h1 : 4096 * b ≤ Q) (h2 : 4096 * a ≤ P) (h3 : P ≤ ha) (h4 : Q ≤ hb) : p ≤ ha + ta + (hb + tb) := by omega
/-- **A gap or a small lens**: `[za, max za zb]` between two linear ends with hints `ha`, `hb` and deviations `ka`, `kb`; `ta`, `tb` whole turns. -/
theorem Good.ugap (hF : F.OK) {N : ℕ} {A : Acc} {a : ℝ → ℤ → ℝ} (h : Good F N A a) (sg : Bool) {ha hb ka kb ta tb : ℕ} (hka : endOK ha ka = true) (hkb : endOK hb kb = true)
    (hta : ta = 0 ∨ ta = TU) (htb : tb = 0 ∨ tb = TU) (hhi : (endP ha ka).hi + ta ≤ 4 * TU ∧ (endP hb kb).hi + tb ≤ 4 * TU)
    (hsp : max ((endP ha ka).hi + ta) ((endP hb kb).hi + tb) ≤ (endP ha ka).lo + ta + TU)
    {φ : Ω → ℝ × ℝ} (hφ : MeasurePreserving φ μ U) {za zb : ℝ → Ω → ℝ} (hzm : ∀ p, Measurable (za p)) (hzm' : ∀ p, Measurable (zb p))
    (hza : ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ᵐ ω ∂μ, |za p ω - (posE ha (φ ω).1 (φ ω).2 p + ta) / F.T| ≤ ka / F.T)
    (hzb : ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ᵐ ω ∂μ, |zb p ω - (posE hb (φ ω).1 (φ ω).2 p + tb) / F.T| ≤ kb / F.T) :
    Good F (N + (F.n + 2)) (NF.ugap F sg ha hb ((endP ha ka).lo + ta) ((endP ha ka).hi + ta) ((endP hb kb).lo + tb) ((endP hb kb).hi + tb) ta tb A)
      fun p i => a p i + sgn sg * (dg μ F.n (fun ω => max (za p ω) (zb p ω)) i - dg μ F.n (za p) i) := by
  clear hta htb
  have hT := hF.tile_pos
  have hT' : (0 : ℝ) < F.T := by exact_mod_cast hT
  have hTU : TU ≤ 2 ^ 43 := by norm_num [TU, NA, STEP]
  obtain ⟨αa, βa, posa, -, -, va, ra, -, la0, la1, ha0, ha1, bva, bPa, -, bka⟩ := endP_spec hka
  obtain ⟨αb, βb, posb, -, -, vb, rb, -, lb0, lb1, hb0, hb1, bvb, bPb, -, bkb⟩ := endP_spec hkb
  obtain ⟨wa, pa, qa, vva, xa0, xa1⟩ := endP_width hka ta
  obtain ⟨wb, pb, qb, vvb, xb0, xb1⟩ := endP_width hkb tb
  -- ranges of the two ends
  have rng : ∀ {hh k t : ℕ} {α β : ℝ} {z : ℝ → Ω → ℝ} (_ : ∀ x y p, posE hh x y p = (1 - p) * (endP hh k).x0 + p * (endP hh k).x1 + α * x + β * y)
      (_ : ∀ p ∈ Set.Icc (0 : ℝ) 1, ((endP hh k).lo : ℝ) ≤ (1 - p) * (endP hh k).x0 + p * (endP hh k).x1 - |α| - |β| - k ∧
        (1 - p) * (endP hh k).x0 + p * (endP hh k).x1 + |α| + |β| + k ≤ (endP hh k).hi)
      (_ : ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ᵐ ω ∂μ, |z p ω - (posE hh (φ ω).1 (φ ω).2 p + t) / F.T| ≤ k / F.T), ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ᵐ ω ∂μ,
        |F.T * z p ω - (posE hh (φ ω).1 (φ ω).2 p + t)| ≤ k ∧ (((endP hh k).lo + t : ℕ) : ℝ) ≤ F.T * z p ω ∧ F.T * z p ω ≤ ((endP hh k).hi + t : ℕ) := by
    intro hh k t α β z hpos hr hz p hp
    have ae2 : ∀ᵐ ω ∂μ, |(φ ω).1| ≤ 1 ∧ |(φ ω).2| ≤ 1 := hφ.quasiMeasurePreserving.ae ae_U
    filter_upwards [hz p hp, ae2] with ω hω ⟨h1, h2⟩
    have e : F.T * z p ω - (posE hh (φ ω).1 (φ ω).2 p + t) = F.T * (z p ω - (posE hh (φ ω).1 (φ ω).2 p + t) / F.T) := by field_simp
    have k1 : |F.T * z p ω - (posE hh (φ ω).1 (φ ω).2 p + t)| ≤ k := by
      rw [e, abs_mul, abs_of_pos hT']
      calc _ ≤ F.T * (k / F.T : ℝ) := mul_le_mul_of_nonneg_left hω hT'.le
        _ = _ := by field_simp
    refine ⟨k1, ?_⟩
    have a1 : |α * (φ ω).1| ≤ |α| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h1
    have a2 : |β * (φ ω).2| ≤ |β| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h2
    have a1 := abs_le.1 a1; have a2 := abs_le.1 a2; have k1 := abs_le.1 k1
    obtain ⟨r1, r2⟩ := hr p hp
    rw [hpos] at k1
    push_cast; constructor <;> linarith
  have aeA := rng (t := ta) posa ra hza
  have aeB := rng (t := tb) posb rb hzb
  have tp := adist_tri (fld hb 41) (fld ha 41) h0
  have tq := adist_tri (fld hb 69) (fld ha 69) h0
  have tv := adist_tri (fld hb 97) (fld ha 97) h0
  obtain ⟨α, β, posd, aα, aβ, dv⟩ := gap_lin ta tb hka hkb
  have xa0' : (endP ha 0).x0 + ta = (endP ha ka).x0 + ta := by rw [xa0]
  have xa1' : (endP ha 0).x1 + ta = (endP ha ka).x1 + ta := by rw [xa1]
  have xb0' : (endP hb 0).x0 + tb = (endP hb kb).x0 + tb := by rw [xb0]
  have xb1' : (endP hb 0).x1 + tb = (endP hb kb).x1 + tb := by rw [xb1]
  obtain ⟨p', hp'⟩ : ∃ p', p' = 4096 * adist (fld hb 41) (fld ha 41) := ⟨_, rfl⟩
  obtain ⟨q', hq'⟩ : ∃ q', q' = 4096 * adist (fld hb 69) (fld ha 69) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = 4096 * adist (fld hb 97) (fld ha 97) := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = ka + kb := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = max (max p' q') 1 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = min p' q' := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = min (cdiv m 2) (cdiv (m * m) (12 * P)) := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (cdiv v 2) (cdiv (v * v) (4 * P)) := ⟨_, rfl⟩
  obtain ⟨l0, hl0⟩ : ∃ l, l = law ((endP hb kb).x0 + tb) ((endP ha ka).x0 + ta) P + c := ⟨_, rfl⟩
  obtain ⟨l1, hl1⟩ : ∃ l, l = law ((endP hb kb).x1 + tb) ((endP ha ka).x1 + ta) P + c := ⟨_, rfl⟩
  obtain ⟨t0, ht0⟩ : ∃ t, t = l0 - (ε + c) / 2 := ⟨_, rfl⟩
  obtain ⟨t1, ht1⟩ : ∃ t, t = l1 - (ε + c) / 2 := ⟨_, rfl⟩
  obtain ⟨k0, hk0⟩ : ∃ k0, k0 = k + (ε + c) - (ε + c) / 2 + ((ε + c) / 2 - min l0 l1) + 2 := ⟨_, rfl⟩
  rw [ugap_eq F sg ha hb _ _ _ _ ta tb A hp' hq' hv wa wb hk xb0' xb1' xa0' xa1' hP hm hc hε hl0 hl1 ht0 ht1 hk0]
  clear xa0 xa1 xb0 xb1 xa0' xa1' xb0' xb1' wa wb rng posa posb ra rb va vb hka hkb hza hzb
  generalize endP ha ka = ea at *
  generalize endP hb kb = eb at *
  generalize adist (fld hb 41) (fld ha 41) = d1 at *
  generalize adist (fld hb 69) (fld ha 69) = d2 at *
  generalize adist (fld hb 97) (fld ha 97) = d3 at *
  generalize adist (fld hb 41) h0 = d4 at *
  generalize adist (fld hb 69) h0 = d5 at *
  generalize adist (fld hb 97) h0 = d6 at *
  generalize adist (fld ha 41) h0 = d7 at *
  generalize adist (fld ha 69) h0 = d8 at *
  generalize adist (fld ha 97) h0 = d9 at *
  obtain hbl | hbl : Nat.ble (eb.hi + tb) (ea.lo + ta) = true ∨ Nat.ble (eb.hi + tb) (ea.lo + ta) = false := by cases Nat.ble (eb.hi + tb) (ea.lo + ta) <;> simp
  · -- the interval is empty
    rw [hbl, cond_true]
    have hbl := Nat.le_of_ble_eq_true hbl
    obtain ⟨g, g'⟩ := h.mono (Nat.le_add_right N (F.n + 2))
    refine ⟨g, fun p hp => ?_⟩
    have e : (fun i => a p i + sgn sg * (dg μ F.n (fun ω => max (za p ω) (zb p ω)) i - dg μ F.n (za p) i)) = a p := by
      ext i
      have : dgt μ (fun ω => max (za p ω) (zb p ω)) = dgt μ (za p) := by
        ext j
        unfold dgt
        refine integral_congr_ae ?_
        filter_upwards [aeA p hp, aeB p hp] with ω h1 h2
        have h3 : ((eb.hi + tb : ℕ) : ℝ) ≤ (ea.lo + ta : ℕ) := by exact_mod_cast hbl
        rw [max_eq_left (le_of_mul_le_mul_left (h2.2.2.trans (h3.trans h1.2.1)) hT')]
      unfold dg; rw [this]; ring
    beta_reduce; rw [e]; exact g' p hp
  rw [hbl, cond_false]
  have bp : p' ≤ ea.hi + ta + (eb.hi + tb) := gap_bp hp' tp pb pa bPa bPb
  have bq : q' ≤ ea.hi + ta + (eb.hi + tb) := gap_bp hq' tq qb qa bPa bPb
  have bv : v ≤ ea.hi + ta + (eb.hi + tb) := gap_bp hv tv vvb.le vva.le bva bvb
  rw [← hp'] at aα; rw [← hq'] at aβ; rw [← hv] at dv
  refine gap_core hF h sg (k := k) aα aβ dv hP hm hc hε (Nat.add_le_add_right (la0.trans ha0) _) hhi.1 hhi.2 hsp (Nat.add_le_add_right hb0 _) (Nat.add_le_add_right hb1 _) bp bq bv
    (hk ▸ add_le_add (bka.trans (Nat.le_add_right _ _)) (bkb.trans (Nat.le_add_right _ _))) hφ hzm hzm' (fun p hp => ?_)
    hl0 hl1 ht0 ht1 hk0
  filter_upwards [aeA p hp, aeB p hp] with ω h1 h2
  refine ⟨?_, h1.2.1, h1.2.2, h2.2.2⟩
  rw [← posd, hk]
  have h3 := abs_le.1 h1.1; have h4 := abs_le.1 h2.1
  push_cast; rw [abs_le]; constructor <;> linarith
end SigmaFifteen.NF
