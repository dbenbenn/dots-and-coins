import Solutions.Sigma15.Ex.FS
import Solutions.Sigma15.Ex.NS
import Solutions.Sigma15.OneRule
/-!
# The hypothesis `RuleIs` of the examples `QF`, `QB`, `QN` for the quadratics `q15`
-/
set_option autoImplicit false
namespace SigmaFifteen.Pr
open Num
theorem ruleF : RuleIs H8_1_1_4.g One.q15 FS.Kn 1048576 := by
  refine ⟨by norm_num, fun l hl i j => (One.q15_K l hl i j).trans ?_⟩
  have e : ∀ l < 12, ∀ i j : Fin 2, (One.kI.getD l #[]).getD (i.1 + j.1) 0 = FS.Kn l i j := by decide +kernel
  rw [e l hl i j]
theorem ruleN : RuleIs H8_1_2_2.g One.q15 NS.Kn 1048576 := by
  refine ⟨by norm_num, fun l hl i j => (One.q15_K l hl i j).trans ?_⟩
  have e : ∀ l < 12, ∀ i j : Fin 2, (One.kI.getD l #[]).getD (i.1 + j.1) 0 = NS.Kn l i j := by decide +kernel
  rw [e l hl i j]
end SigmaFifteen.Pr
#print axioms SigmaFifteen.Pr.ruleF
#print axioms SigmaFifteen.Pr.ruleN
