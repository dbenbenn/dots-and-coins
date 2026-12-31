import StoreRuns
import Solutions.Sigma15.StoS
set_option maxHeartbeats 0
set_option autoImplicit false
namespace SigmaFifteen.Sto.Data
open SigmaFifteen.One OneArc
/-- cells 1022, r from 1.50018 to 1.99921; 0 values guessed -/
theorem srun9 : (runs[9]!).run.OK 12 b15 q15 := runB_ok (lev := 6) (s := 0) (levS := 0) (levM := 9) (τ := [(500, 4000, 500), (125, 1000, 125)]) (by decide) (by decide) (by decide) (by native_decide)
end SigmaFifteen.Sto.Data
