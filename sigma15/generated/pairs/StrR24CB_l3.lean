import Solutions.Sigma15.StoW
import StoreB
import SetCB5y
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneR24CB_l3
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finP24/row/R24CB_l3.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨141, #[(71, 3, 0), (71, 4, 3075), (71, 4, 7175)], (include_str "/tmp/sigma15-native/finP24/row/R24CB_l3.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept true SetCB5y.Z SetCB5y.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF true T SetCB5y.Z SetCB5y.E SetCB5y.o 1048576 K B L
end SigmaFifteen.Sto.OneR24CB_l3
