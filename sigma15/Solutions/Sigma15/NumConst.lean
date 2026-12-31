import Solutions.Sigma15.OneRule
import Solutions.Sigma15.NumGrid
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
/-! # The constant of the certificate: `Facts.const` from the areas of the bins -/
set_option autoImplicit false
namespace SigmaFifteen.Num
open MeasureTheory SigmaFourteen SigmaFifteen SigmaFifteen.One Finset
/-- the area of the unit disk in the coordinates `(p, q)` -/
theorem vol_Disk : volume.real Disk = Real.pi / √3 := by
  have h3 : (0 : ℝ) < √3 := by positivity
  let f : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ := LinearMap.prodMap LinearMap.id (√3 • LinearMap.id)
  have hdet : LinearMap.det f = √3 := by simp [f, LinearMap.det_prodMap]
  let B : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 < 1}
  have hB : volume B = ENNReal.ofReal Real.pi := by
    have h := Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv B
    rw [← h]
    have : Complex.measurableEquivRealProd ⁻¹' B = Metric.ball (0 : ℂ) 1 := by
      ext z
      simp only [B, Set.mem_preimage, Set.mem_ofPred_eq, Complex.measurableEquivRealProd_apply, mem_ball_zero_iff]
      rw [← sq_lt_one_iff₀ (norm_nonneg z), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring_nf
    rw [this, Complex.volume_ball]
    simp [ENNReal.ofReal, Real.toNNReal_of_nonneg Real.pi_pos.le]
    rfl
  have hD : (Disk : Set PQ) = f ⁻¹' B := by
    ext y
    have : (√3 * y.2) ^ 2 = 3 * y.2 ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
    simp [Disk, B, f, nsq, this]
  rw [measureReal_def, hD, Measure.addHaar_preimage_linearMap volume (by rw [hdet]; exact h3.ne'), hdet, hB, ← ENNReal.ofReal_mul (abs_nonneg _), ENNReal.toReal_ofReal (by positivity),
    abs_of_pos (by positivity)]
  field_simp
/-- the sum of the constant terms over the bins, rounded down -/
def constZ (g : GridD) (c : ℕ → ℤ) : ℤ := ∑ i ∈ g.I, if 0 ≤ c (i.1 / g.ns) then c (i.1 / g.ns) * g.V0 i else c (i.1 / g.ns) * g.V1 i
/-- **`Facts.const`** for the unit of area `10^4 √3`, `c = 2^21 c0` -/
theorem const_ge {g : GridD} (hg : g.VolOK) {q : ℕ → Quad} {c : ℕ → ℤ} (hc : ∀ l < g.L, ((q l).c0 : ℝ) = c l / 2 ^ 21) :
    10000 * (Real.pi + 12 * constZ g c / 2 ^ 61) ≤ 10000 * √3 * Cterm g.L g.bd q := by
  have hB := grid_bins' hg
  have hbd : ∀ l, 0 < g.bd l := fun l => by unfold GridD.bd; positivity
  have h3 : (0 : ℝ) < √3 := by positivity
  have e1 : ∑ l ∈ range g.L, ((q l).c0 : ℝ) * volume.real (Band g.bd l) = ∑ i ∈ g.I, 12 * (((q (i.1 / g.ns)).c0 : ℝ) * volume.real (g.R i)) := by
    rw [← sum_fiberwise_of_maps_to (s := g.I) (t := range g.L) (g := fun i => i.1 / g.ns) fun i hi => mem_range.2 (hB.band i hi)]
    refine sum_congr rfl fun l hl => ?_
    rw [hB.volume (mem_range.1 hl) (hbd l), mul_sum, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [(mem_filter.1 hi).2]; ring
  have key : (constZ g c : ℝ) ≤ ∑ i ∈ g.I, 2 ^ 61 * √3 * (((q (i.1 / g.ns)).c0 : ℝ) * volume.real (g.R i)) := by
    unfold constZ; push_cast
    refine sum_le_sum fun i hi => ?_
    rw [hc _ (hB.band i hi)]
    have a := hg.lo i hi
    have b := hg.up i hi
    split_ifs with h
    · have h' : (0 : ℝ) ≤ c (i.1 / g.ns) := by exact_mod_cast h
      nlinarith [mul_le_mul_of_nonneg_left a h']
    · have h' : (c (i.1 / g.ns) : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 h).le
      nlinarith [mul_le_mul_of_nonpos_left b h']
  rw [Cterm, vol_Disk, e1, mul_add, mul_add]
  have e2 : 10000 * √3 * (Real.pi / √3) = 10000 * Real.pi := by field_simp
  rw [e2, ← mul_sum]
  rw [← mul_sum] at key
  nlinarith
end SigmaFifteen.Num
