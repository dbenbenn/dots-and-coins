import StoreCert
import Solutions.Sigma15.StoF
set_option maxHeartbeats 0
set_option autoImplicit false
namespace SigmaFifteen.Sto.Cert
open Data
theorem fine : fineB raw.tab cert runs1 (-692187) = true := by native_decide
end SigmaFifteen.Sto.Cert
