import StoreCert
import Solutions.Sigma15R.TriI
import FarData
set_option maxHeartbeats 0
set_option autoImplicit false
namespace SigmaFifteen.FarR.Data
open SigmaFifteen.Sto SigmaFifteen.Sto.Data
def l2 : List (ℕ × ℕ) := [(0, cert.X.size - 1)]
theorem cov2 : coverF l2 cert.X.size = true := by native_decide
def chk : Bool := let D := dat raw.tab cert; far23 D cert farC && l2.all fun r => far1 D cert farC r.1 r.2
theorem chk_ok : chk = true := by native_decide
theorem f23 : far23 (dat raw.tab cert) cert farC = true := by
  have h := chk_ok
  unfold chk at h
  simp only [Bool.and_eq_true] at h
  exact h.1
theorem f1 : ∀ r ∈ l2, far1 (dat raw.tab cert) cert farC r.1 r.2 = true := by
  have h := chk_ok
  unfold chk at h
  simp only [Bool.and_eq_true] at h
  exact List.all_eq_true.1 h.2
end SigmaFifteen.FarR.Data
