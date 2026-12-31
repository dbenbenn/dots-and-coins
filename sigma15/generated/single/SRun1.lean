import StoreRuns
import Solutions.Sigma15.StoS
set_option maxHeartbeats 0
set_option autoImplicit false
namespace SigmaFifteen.Sto.Data
open SigmaFifteen.One OneArc
/-- cells 1608, r from 0.00030 to 0.00183; 0 values guessed -/
theorem srun1 : (runs[1]!).run.OK 12 b15 q15 := runB_ok (lev := 6) (s := 7) (levS := 6) (levM := 9) (τ := [(200, 1000, 200), (50, 250, 50)]) (by decide) (by decide) (by decide) (by native_decide)
end SigmaFifteen.Sto.Data
