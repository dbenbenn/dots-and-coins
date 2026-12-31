import StoreRuns1
import Solutions.Sigma15.StoS
set_option maxHeartbeats 0
set_option autoImplicit false
namespace SigmaFifteen.Sto.Data
open SigmaFifteen.One OneArc
/-- cells 554, r from 3.46033 to 3.49414; 0 values guessed -/
theorem sfix18 : (runs1[18]!).run.OK 12 b15 q15 := runB_ok (lev := 6) (s := 0) (levS := 0) (levM := 9) (τ := [(200, 1000, 200), (50, 250, 50)]) (by decide) (by decide) (by decide) (by native_decide)
end SigmaFifteen.Sto.Data
