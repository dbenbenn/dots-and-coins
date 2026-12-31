import StoreRuns1
import Solutions.Sigma15.StoS
set_option maxHeartbeats 0
set_option autoImplicit false
namespace SigmaFifteen.Sto.Data
open SigmaFifteen.One OneArc
/-- cells 2048, r from 16.00012 to 16.50012; 0 values guessed -/
theorem sfix51 : (runs1[51]!).run.OK 12 b15 q15 := runB_ok (lev := 6) (s := 0) (levS := 0) (levM := 9) (τ := [(500, 4000, 500), (125, 1000, 125)]) (by decide) (by decide) (by decide) (by native_decide)
end SigmaFifteen.Sto.Data
