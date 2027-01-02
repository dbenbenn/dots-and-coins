import Solutions.Sigma15R.OneIf
import Solutions.Sigma15R.TriV
/-! # One far partner: the circle means of `FS` and `FB` are `s3` and `nb` -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.FarR.OneB
open MeasureTheory SigmaFourteen SigmaFifteen SigmaFifteen.One Finset

theorem sym_FS : PartH.Sym FS := by
  have h := symFF pS qS
  exact ⟨fun x i j => by unfold FS; rw [h.lat], fun x => by unfold FS; rw [h.rot], fun x => by unfold FS; rw [h.ref]⟩
theorem sym_FB : PartH.Sym FB := by
  have h := symFF 0 kB
  exact ⟨fun x i j => by unfold FB; rw [h.lat], fun x => by unfold FB; rw [h.rot], fun x => by unfold FB; rw [h.ref]⟩

/-- the circle mean of `FF`, times a constant -/
theorem avg_FF (p q : ℕ → ℝ) (d r : ℝ) : HasAvg (fun α => d * FF p q (circ r α))
    (d * (κ * ∑ l ∈ range 3, (p l * mean1 fM (Band b15 l) r) + κ * ∑ l ∈ range 3, (q l * mean1 fN (Band b15 l) r))) := by
  have m : ∀ l, HasAvg (fun α => ∫ y in Band b15 l, fM (circ r α) y) (mean1 fM (Band b15 l) r) := fun l => by
    simpa only [add_zero] using hasAvg_one good_fM (Band_subset b15 l) r 0
  have n : ∀ l, HasAvg (fun α => ∫ y in Band b15 l, fN (circ r α) y) (mean1 fN (Band b15 l) r) := fun l => by
    simpa only [add_zero] using hasAvg_one good_fN (Band_subset b15 l) r 0
  unfold FF
  simp only [sum_range_succ, sum_range_zero, zero_add]
  exact ((((((m 0).mul (p 0)).add ((m 1).mul (p 1))).add ((m 2).mul (p 2))).mul κ).add
    (((((n 0).mul (q 0)).add ((n 1).mul (q 1))).add ((n 2).mul (q 2))).mul κ)).mul d

theorem avg_FS : ∀ r, 0 < r → HasAvg (fun α => FS (circ r α)) (s3 r) := fun r _ => by
  have h := avg_FF pS qS (1 / (13 * 2 ^ 20)) r
  have e : (fun α => FS (circ r α)) = fun α => 1 / (13 * 2 ^ 20) * FF pS qS (circ r α) := by ext α; unfold FS; ring
  rw [e]; convert h using 1
  unfold s3 Sterm
  simp only [sum_range_succ, sum_range_zero, zero_add]
  norm_num [q15, qI, pS, qS, BB, La]; ring
theorem avg_FB : ∀ r, 0 < r → HasAvg (fun α => FB (circ r α)) (nb r) := fun r _ => by
  have h := avg_FF 0 kB (1 / 2 ^ 20) r
  have e : (fun α => FB (circ r α)) = fun α => 1 / 2 ^ 20 * FF 0 kB (circ r α) := by ext α; unfold FB; ring
  rw [e]; convert h using 1
  unfold nb
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [q15_K 0 (by norm_num), q15_K 1 (by norm_num), q15_K 2 (by norm_num)]
  norm_num [kI, kB, abs_of_nonpos]; ring
end SigmaFifteen.FarR.OneB
#print axioms SigmaFifteen.FarR.OneB.sym_FS
#print axioms SigmaFifteen.FarR.OneB.sym_FB
#print axioms SigmaFifteen.FarR.OneB.avg_FS
#print axioms SigmaFifteen.FarR.OneB.avg_FB
