import StoreCert
import Solutions.Sigma15.StoF
set_option maxHeartbeats 0
set_option autoImplicit false
namespace SigmaFifteen.Sto.Cert
open Data
/-- cells of the largest side -/
def l5 : List (ℕ × ℕ) := [(475, 545)]
def chk5 : Bool := let D := dat raw.tab cert; l5.all fun r => D.run 10 r.1 r.2 && D.runT 10 r.1 r.2
theorem c5 : chk5 = true := by native_decide
theorem t5 : ∀ r ∈ l5, (dat raw.tab cert).run 10 r.1 r.2 = true ∧ (dat raw.tab cert).runT 10 r.1 r.2 = true := fun r hr => by
  have := List.all_eq_true.1 c5 r hr
  rwa [Bool.and_eq_true] at this
end SigmaFifteen.Sto.Cert
