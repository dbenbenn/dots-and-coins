import Solutions.Sigma15.StoW
import StoreB
import SetCB3y
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneR11CB3y_l2
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finP11/row/R11CB3y_l2.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨241, #[(118, 3, 0), (118, 3, 3075)], (include_str "/tmp/sigma15-native/finP11/row/R11CB3y_l2.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept true SetCB3y.Z SetCB3y.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF true T SetCB3y.Z SetCB3y.E SetCB3y.o 1048576 K B L
end SigmaFifteen.Sto.OneR11CB3y_l2
