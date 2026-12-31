import Solutions.Sigma15.StoW
import StoreB
import SetCB4y
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneE6
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finE/row/E6.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨240, #[(118, 2, 0), (118, 2, 2050), (118, 2, 4100)], (include_str "/tmp/sigma15-native/finE/row/E6.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept false SetCB4y.Z SetCB4y.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF false T SetCB4y.Z SetCB4y.E SetCB4y.o 1048576 K B L
end SigmaFifteen.Sto.OneE6
