import StoreRuns
import Solutions.Sigma15.StoS
set_option maxHeartbeats 0
set_option autoImplicit false
namespace SigmaFifteen.Sto.Data
open SigmaFifteen.One OneArc
/-- cells 1147, r from 2.06006 to 2.20007; 0 values guessed -/
theorem srun15 : (runs[15]!).run.OK 12 b15 q15 := runB_ok (lev := 6) (s := 0) (levS := 0) (levM := 9) (τ := [(200, 1000, 200), (50, 250, 50)]) (by decide) (by decide) (by decide) (by native_decide)
end SigmaFifteen.Sto.Data
