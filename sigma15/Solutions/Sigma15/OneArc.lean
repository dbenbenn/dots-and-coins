import Solutions.Sigma15.Disks
import Solutions.Sigma15.Avg
/-!
# The one-partner bound by arcs: means over the circle at a fixed point `y`

For a lattice point `a` the partner `x = circ r α` with `x + a` in the disk of radius `√(nsq z)` about `z` runs through an arc of half length
`arccos (xf r a z)`; `arccos` is `0` beyond `1`, so the formula also holds for an empty arc. Means are taken over `t ∈ [0, 1]`, `α = 2 π t`.
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen
open MeasureTheory SigmaFourteen Finset

/-- the cosine of half the arc of the lattice point `l` at `z`; `R = √(nsq (l - z))` -/
def xf (r : ℝ) (l z : PQ) : ℝ := (r ^ 2 + nsq l - 2 * ip z l) / (2 * r * √(nsq (l - z)))
/-- the lattice point with index `a` -/
abbrev lp (a : ℤ × ℤ) : PQ := latPt a.1 a.2
/-- the normalized measure of the arc -/
def hf (r : ℝ) (l z : PQ) : ℝ := Real.arccos (xf r l z) / Real.pi
/-- mean over the circle of `1 - N`-/
def PN (r : ℝ) (y : PQ) : ℝ := ∫ t in (0 : ℝ)..1, (1 - fN (circ r (2 * Real.pi * t)) y)
/-- mean over the circle of `1 - M`-/
def PM (r : ℝ) (y : PQ) : ℝ := ∫ t in (0 : ℝ)..1, (1 - fM (circ r (2 * Real.pi * t)) y)
/-- normalized measure of the overlap of the arcs of `a` and `b` -/
def ov (r : ℝ) (a b : ℤ × ℤ) (y : PQ) : ℝ :=
  ∫ t in (0 : ℝ)..1, Disks.dN (circ r (2 * Real.pi * t)) y a * Disks.dN (circ r (2 * Real.pi * t)) y b
/-- the angle between `l - z` and `l' - z` -/
def ang2 (l l' z : PQ) : ℝ := Real.arccos (ip (l - z) (l' - z) / (√(nsq (l - z)) * √(nsq (l' - z))))
/-- (cross product of `l - z` and `l' - z`) `/ √3`; affine in `z` -/
def crs (l l' z : PQ) : ℝ := (l.1 - z.1) * (l'.2 - z.2) - (l.2 - z.2) * (l'.1 - z.1)

theorem crs_affine (l l' z : PQ) : crs l l' z = (l.1 * l'.2 - l.2 * l'.1) + z.1 * (l.2 - l'.2) + z.2 * (l'.1 - l.1) := by unfold crs; ring

namespace OneArc
open Disks

theorem nsq_sub_comm (u v : PQ) : nsq (u - v) = nsq (v - u) := by simp only [nsq, Prod.fst_sub, Prod.snd_sub]; ring

theorem xf_eq_gc (r : ℝ) (l z : PQ) : xf r l z = gc (nsq z) √(nsq (z - l)) r := by
  rw [gc, Real.sq_sqrt (PartA1.nsq_nonneg _), xf, nsq_sub_comm l z]
  congr 1
  simp only [nsq, ip, Prod.fst_sub, Prod.snd_sub]; ring

theorem exists_circ (c : PQ) : ∃ φ, c = circ √(nsq c) φ := by
  obtain ⟨β, h⟩ := PartA2.exists_rot_eq_circ c
  refine ⟨0 + β, ?_⟩
  rw [← h 0]; ext <;> simp [rot]

theorem int_turn {F : ℝ → ℝ} (hF : Function.Periodic F (2 * Real.pi)) (φ : ℝ) :
    ∫ t in (0 : ℝ)..1, F (2 * Real.pi * t) = (2 * Real.pi)⁻¹ * ∫ s in (φ - Real.pi)..(φ + Real.pi), F s := by
  rw [intervalIntegral.integral_comp_mul_left F (by positivity : 2 * Real.pi ≠ 0), mul_zero, mul_one, smul_eq_mul]
  congr 1
  have := hF.intervalIntegral_add_eq 0 (φ - Real.pi)
  rw [zero_add] at this
  rw [this]; congr 1; ring

theorem int_Icc {φ u v : ℝ} (h0 : φ - Real.pi ≤ u) (h1 : u ≤ v) (h2 : v ≤ φ + Real.pi) :
    ∫ s in (φ - Real.pi)..(φ + Real.pi), (Set.Icc u v).indicator (fun _ => (1 : ℝ)) s = v - u := by
  rw [intervalIntegral.integral_of_le (by linarith), setIntegral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one]
  have a : volume.real (Set.Ioc u v) ≤ volume.real (Set.Ioc (φ - Real.pi) (φ + Real.pi) ∩ Set.Icc u v) :=
    measureReal_mono (fun x hx => ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, hx.1.le, hx.2⟩)
      ((measure_mono Set.inter_subset_right).trans_lt measure_Icc_lt_top).ne
  have b : volume.real (Set.Ioc (φ - Real.pi) (φ + Real.pi) ∩ Set.Icc u v) ≤ volume.real (Set.Icc u v) :=
    measureReal_mono Set.inter_subset_right measure_Icc_lt_top.ne
  rw [Real.volume_real_Ioc_of_le h1] at a
  rw [Real.volume_real_Icc_of_le h1] at b
  exact le_antisymm b a

theorem ii_ind (S : Set ℝ) (hS : MeasurableSet S) (a b : ℝ) : IntervalIntegrable (S.indicator fun _ => (1 : ℝ)) volume a b := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun (measurable_const.indicator hS).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  by_cases h : x ∈ S <;> simp [h]

open Classical in
/-- The measure of an arc, closed. -/
theorem int_arc_le {g : ℝ} (hg : -1 ≤ g) (φ : ℝ) :
    ∫ t in (0 : ℝ)..1, (if g ≤ Real.cos (2 * Real.pi * t - φ) then (1 : ℝ) else 0) = Real.arccos g / Real.pi := by
  have hp := Real.pi_pos
  rw [int_turn (F := fun s => if g ≤ Real.cos (s - φ) then (1 : ℝ) else 0) (fun s => by
    simp only [show s + 2 * Real.pi - φ = s - φ + 2 * Real.pi by ring, Real.cos_add_two_pi]) φ]
  by_cases h1 : g ≤ 1
  · rw [intervalIntegral.integral_congr (g := (Set.Icc (φ - Real.arccos g) (φ + Real.arccos g)).indicator fun _ => 1),
      int_Icc (by linarith [Real.arccos_le_pi g]) (by linarith [Real.arccos_nonneg g]) (by linarith [Real.arccos_le_pi g])]
    · field_simp; ring
    · intro s hs
      rw [Set.uIcc_of_le (by linarith)] at hs
      have := le_cos_iff hg h1 (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩ : |s - φ| ≤ Real.pi)
      simp only [this, Set.indicator, Set.mem_Icc, abs_le]
      refine if_congr ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩, fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩ rfl rfl
  · push Not at h1
    rw [Real.arccos_of_one_le h1.le]
    have : ∀ s : ℝ, ¬ g ≤ Real.cos (s - φ) := fun s h => absurd (h.trans (Real.cos_le_one _)) (not_le.2 h1)
    simp [this]

open Classical in
/-- The measure of an arc, open. -/
theorem int_arc_lt {g : ℝ} (hg : -1 ≤ g) (φ : ℝ) :
    ∫ t in (0 : ℝ)..1, (if g < Real.cos (2 * Real.pi * t - φ) then (1 : ℝ) else 0) = Real.arccos g / Real.pi := by
  rw [← int_arc_le hg φ]
  have hp := Real.pi_pos
  rw [int_turn (F := fun s => if g ≤ Real.cos (s - φ) then (1 : ℝ) else 0) (fun s => by
    simp only [show s + 2 * Real.pi - φ = s - φ + 2 * Real.pi by ring, Real.cos_add_two_pi]) φ,
    int_turn (F := fun s => if g < Real.cos (s - φ) then (1 : ℝ) else 0) (fun s => by
    simp only [show s + 2 * Real.pi - φ = s - φ + 2 * Real.pi by ring, Real.cos_add_two_pi]) φ]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  have h2 : ∀ᵐ s : ℝ, s ∉ ({φ - Real.arccos g, φ + Real.arccos g} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.1 ((Set.toFinite _).measure_zero _)
  filter_upwards [h2] with s hs hs'
  rw [Set.uIoc_of_le (by linarith)] at hs'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hs
  refine if_congr ⟨le_of_lt, fun h => ?_⟩ rfl rfl
  by_cases h1 : g ≤ 1
  · have ht : |s - φ| ≤ Real.pi := abs_le.2 ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
    rw [lt_cos_iff hg h1 ht]
    refine lt_of_le_of_ne ((le_cos_iff hg h1 ht).1 h) fun e => ?_
    rcases abs_choice (s - φ) with h' | h' <;> rw [h'] at e
    · exact hs.2 (by linarith)
    · exact hs.1 (by linarith)
  · exact absurd (h.trans (Real.cos_le_one _)) h1

/-- Two arcs with centers at most a half turn apart. -/
theorem int_two {g g' φ φ' LB : ℝ} (hg : -1 ≤ g) (hg' : -1 ≤ g') (hφ : |φ - φ'| ≤ Real.pi) (h1 : LB ≤ 2 * Real.arccos g) (h2 : LB ≤ 2 * Real.arccos g')
    (h3 : LB ≤ Real.arccos g + Real.arccos g' - |φ - φ'|) :
    LB / (2 * Real.pi) ≤ ∫ s in (φ - Real.pi)..(φ + Real.pi), (2 * Real.pi)⁻¹ *
      ({s | g ≤ Real.cos (s - φ)}.indicator (fun _ => (1 : ℝ)) s * {s | g' ≤ Real.cos (s - φ')}.indicator (fun _ => (1 : ℝ)) s) := by
  have hp := Real.pi_pos
  have m1 : ∀ g φ : ℝ, MeasurableSet {s : ℝ | g ≤ Real.cos (s - φ)} := fun g φ => measurableSet_le measurable_const (by fun_prop)
  rw [intervalIntegral.integral_const_mul, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have e : ∀ s, {s | g ≤ Real.cos (s - φ)}.indicator (fun _ => (1 : ℝ)) s * {s | g' ≤ Real.cos (s - φ')}.indicator (fun _ => (1 : ℝ)) s =
      ({s | g ≤ Real.cos (s - φ)} ∩ {s | g' ≤ Real.cos (s - φ')}).indicator (fun _ => (1 : ℝ)) s := fun s => by
    by_cases a : g ≤ Real.cos (s - φ) <;> by_cases b : g' ≤ Real.cos (s - φ') <;> simp [Set.indicator, a, b]
  simp only [e]
  have a0 := Real.arccos_nonneg g
  have a0' := Real.arccos_nonneg g'
  have a1 := Real.arccos_le_pi g
  have a1' := Real.arccos_le_pi g'
  set u := max (φ - Real.arccos g) (φ' - Real.arccos g') with hu
  set v := min (φ + Real.arccos g) (φ' + Real.arccos g') with hv
  have hab := abs_le.1 (le_refl |φ - φ'|)
  have hL : LB ≤ v - u := by
    rcases max_cases (φ - Real.arccos g) (φ' - Real.arccos g') with ⟨h, _⟩ | ⟨h, _⟩ <;>
    rcases min_cases (φ + Real.arccos g) (φ' + Real.arccos g') with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [hu, hv, h, h'] <;> linarith [hab.1, hab.2]
  by_cases hneg : LB ≤ 0
  · exact hneg.trans (intervalIntegral.integral_nonneg (by linarith) fun s _ => Set.indicator_nonneg (fun _ _ => zero_le_one) s)
  push Not at hneg
  have hv1 : v ≤ φ + Real.arccos g := min_le_left _ _
  have hv2 : v ≤ φ' + Real.arccos g' := min_le_right _ _
  have hu1 : φ - Real.arccos g ≤ u := le_max_left _ _
  have hu2 : φ' - Real.arccos g' ≤ u := le_max_right _ _
  have gl : ∀ {g : ℝ}, 0 < Real.arccos g → g ≤ 1 := fun {g} h => (Real.arccos_pos.1 h).le
  rw [← int_Icc (φ := φ) (u := u) (v := v) (by linarith) (by linarith) (by linarith)] at hL
  refine hL.trans (intervalIntegral.integral_mono_on (by linarith) (ii_ind _ measurableSet_Icc _ _) (ii_ind _ ((m1 _ _).inter (m1 _ _)) _ _) fun s _ => ?_)
  refine Set.indicator_le_indicator_of_subset (fun s hs => ?_) (fun _ => zero_le_one) s
  have k1 : |s - φ| ≤ Real.arccos g := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have k2 : |s - φ'| ≤ Real.arccos g' := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  exact ⟨(le_cos_iff hg (gl (by linarith)) (k1.trans a1)).2 k1, (le_cos_iff hg' (gl (by linarith)) (k2.trans a1')).2 k2⟩

end OneArc
end SigmaFifteen
