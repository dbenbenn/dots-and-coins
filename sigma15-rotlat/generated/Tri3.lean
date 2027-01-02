import StoreCert
import Solutions.Sigma15.StoF
set_option maxHeartbeats 0
set_option autoImplicit false
namespace SigmaFifteen.Sto.Cert
open Data
/-- cells of the largest side -/
def l3 : List (ℕ × ℕ) := [(261, 334)]
def chk3 : Bool := let D := dat raw.tab cert; l3.all fun r => D.run 10 r.1 r.2 && D.runT 10 r.1 r.2
theorem c3 : chk3 = true := by native_decide
theorem t3 : ∀ r ∈ l3, (dat raw.tab cert).run 10 r.1 r.2 = true ∧ (dat raw.tab cert).runT 10 r.1 r.2 = true := fun r hr => by
  have := List.all_eq_true.1 c3 r hr
  rwa [Bool.and_eq_true] at this
end SigmaFifteen.Sto.Cert
