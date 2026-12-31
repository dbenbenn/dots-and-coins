import Solutions.Sigma15.SxDef
/-!
# Up to 16384 tiles: the unit
Copy of `NumGeo6.lean` for the unit and the accumulators of `SxDef.lean`, made by `native/pairs/clone`.
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.NF
open SigmaFifteen.Num hiding sq
open MeasureTheory SigmaFourteen Pol Arcs
theorem TU_eq : (TU : ℝ) = NA * STEP := by rw [TU, mul', Nat.cast_mul]
/-- radians per unit, times `2 ^ 40` -/
theorem unit_mem : 1 ≤ 2 * Real.pi * 2 ^ 40 / TU ∧ 2 * Real.pi * 2 ^ 40 / TU ≤ 1 + 1 / 2 ^ 30 := by
  have h1 := Real.pi_gt_d20; have h2 := Real.pi_lt_d20
  have e : (TU : ℝ) = 6908435300352 := by rw [TU_eq]; norm_num [NA, STEP]
  rw [e]; constructor
  · rw [le_div_iff₀ (by norm_num)]; norm_num at h1 h2 ⊢; linarith
  · rw [div_le_iff₀ (by norm_num)]; norm_num at h1 h2 ⊢; linarith
theorem rad_posE (h : ℕ) (x y p : ℝ) : rad (posE h x y p) = tang (h % 8192) + 2 * Real.pi * 2 ^ 40 / TU * ((thPol h).ev x y (2 * p - 1) / 2 ^ 28) := by
  have e : (thPol h).ev x y (2 * p - 1) = ((fld h 13 : ℝ) - h0) + ((fld h 41 : ℝ) - h0) * x + ((fld h 69 : ℝ) - h0) * y + ((fld h 97 : ℝ) - h0) * (2 * p - 1) := by
    simp only [ev, thPol]; push_cast; ring
  have h1 : (NA : ℝ) ≠ 0 := by norm_num [NA]
  have h2 : (STEP : ℝ) ≠ 0 := by norm_num [STEP]
  rw [e, rad, posE, TU_eq, tang]
  generalize (NA : ℝ) = n at *
  generalize (STEP : ℝ) = m at *
  field_simp
  ring

end SigmaFifteen.NF
