import StoreRuns1
import Solutions.Sigma15.StoS
set_option maxHeartbeats 0
set_option autoImplicit false
namespace SigmaFifteen.Sto.Data
open SigmaFifteen.One OneArc
/-- cells 2048, r from 52.00012 to 53.00012; 0 values guessed -/
theorem sfix101 : (runs1[101]!).run.OK 12 b15 q15 := runB_ok (lev := 6) (s := 0) (levS := 0) (levM := 9) (τ := [(1000, 8000, 1000), (250, 2000, 250)]) (by decide) (by decide) (by decide) (by native_decide)
end SigmaFifteen.Sto.Data
