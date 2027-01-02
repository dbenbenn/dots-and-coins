import Solutions.Sigma14.PartH11
import Solutions.Sigma14.PartJ0
set_option autoImplicit false
namespace SigmaFourteen.PartH
open MeasureTheory Set

/-- The final theorem for `K`: a band that passes the kernel check has `Kbar r ≤ g/2^24` on it. -/
theorem band_K {ρ : ℝ} {WT BT : Tr} (hang : AngOK WT) (hblk : BlkOK K ρ BT)
    {R0 ETA RHO g : ℕ} {L : List ℕ} (h : bandOk WT BT R0 ETA RHO g L = true) (hρ : (RHO : ℝ) / 2 ^ 40 ≤ ρ)
    (hint : ∀ r : ℝ, IntervalIntegrable (fun α => K (circ r α)) volume 0 (Real.pi / 6))
    {r : ℝ} (hr : 0 < r) (hη : |r - (R0 : ℝ) / 2 ^ 40| ≤ (ETA : ℝ) / 2 ^ 40) :
    Kbar r ≤ (g : ℝ) / 2 ^ 24 := by
  rw [PartC1.Kbar_eq]
  exact band_sound PartJ.symK hang hblk h hρ hint hr hη

/-- The final theorem for `Ebar`: `Ebar r ≥ C - g/2^24`. -/
theorem band_E {ρ : ℝ} {WT BT : Tr} (C : ℝ) (hang : AngOK WT) (hblk : BlkOK (fun x => C - E x) ρ BT)
    {R0 ETA RHO g : ℕ} {L : List ℕ} (h : bandOk WT BT R0 ETA RHO g L = true) (hρ : (RHO : ℝ) / 2 ^ 40 ≤ ρ)
    (hint : ∀ r : ℝ, IntervalIntegrable (fun α => C - E (circ r α)) volume 0 (Real.pi / 6))
    {r : ℝ} (hr : 0 < r) (hη : |r - (R0 : ℝ) / 2 ^ 40| ≤ (ETA : ℝ) / 2 ^ 40) :
    C - (g : ℝ) / 2 ^ 24 ≤ Ebar r := by
  have H := band_sound (PartJ.symE C) hang hblk h hρ hint hr hη
  have hE : IntervalIntegrable (fun α => E (circ r α)) volume 0 (Real.pi / 6) := by
    have := (intervalIntegrable_const (c := C) (μ := volume) (a := 0) (b := Real.pi / 6)).sub (hint r)
    simpa using this
  have hI : ∫ α in (0 : ℝ)..(Real.pi / 6), (C - E (circ r α)) =
      C * (Real.pi / 6) - ∫ α in (0 : ℝ)..(Real.pi / 6), E (circ r α) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hE]; simp; ring
  rw [hI] at H
  rw [PartC1.Ebar_eq]
  have hp : 0 < Real.pi := Real.pi_pos
  have : 6 / Real.pi * (C * (Real.pi / 6) - ∫ α in (0 : ℝ)..(Real.pi / 6), E (circ r α)) =
      C - 6 / Real.pi * ∫ α in (0 : ℝ)..(Real.pi / 6), E (circ r α) := by field_simp
  linarith

/-- A list of bands: each is forced separately. -/
theorem bands_K {ρ : ℝ} {WT BT : Tr} (hang : AngOK WT) (hblk : BlkOK K ρ BT) {RHO : ℕ}
    {B : List (ℕ × ℕ × ℕ × List ℕ)} (h : bandsOk WT BT RHO B = true) (hρ : (RHO : ℝ) / 2 ^ 40 ≤ ρ)
    (hint : ∀ r : ℝ, IntervalIntegrable (fun α => K (circ r α)) volume 0 (Real.pi / 6))
    {b : ℕ × ℕ × ℕ × List ℕ} (hb : b ∈ B) {r : ℝ} (hr : 0 < r)
    (hη : |r - (b.1 : ℝ) / 2 ^ 40| ≤ (b.2.1 : ℝ) / 2 ^ 40) : Kbar r ≤ (b.2.2.1 : ℝ) / 2 ^ 24 :=
  band_K hang hblk (bandsOk_mem h hb) hρ hint hr hη

theorem bands_E {ρ : ℝ} {WT BT : Tr} (C : ℝ) (hang : AngOK WT) (hblk : BlkOK (fun x => C - E x) ρ BT) {RHO : ℕ}
    {B : List (ℕ × ℕ × ℕ × List ℕ)} (h : bandsOk WT BT RHO B = true) (hρ : (RHO : ℝ) / 2 ^ 40 ≤ ρ)
    (hint : ∀ r : ℝ, IntervalIntegrable (fun α => C - E (circ r α)) volume 0 (Real.pi / 6))
    {b : ℕ × ℕ × ℕ × List ℕ} (hb : b ∈ B) {r : ℝ} (hr : 0 < r)
    (hη : |r - (b.1 : ℝ) / 2 ^ 40| ≤ (b.2.1 : ℝ) / 2 ^ 40) : C - (b.2.2.1 : ℝ) / 2 ^ 24 ≤ Ebar r :=
  band_E C hang hblk (bandsOk_mem h hb) hρ hint hr hη

end SigmaFourteen.PartH
