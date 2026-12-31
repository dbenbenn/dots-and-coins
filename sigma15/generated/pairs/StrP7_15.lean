import Solutions.Sigma15.StoW
import StoreB
import SetCB5y
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneP7_15
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finP7/row/P7_15.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨143, #[(73, 2, 0), (73, 2, 2050)], (include_str "/tmp/sigma15-native/finP7/row/P7_15.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept false SetCB5y.Z SetCB5y.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF false T SetCB5y.Z SetCB5y.E SetCB5y.o 1048576 K B L
end SigmaFifteen.Sto.OneP7_15
