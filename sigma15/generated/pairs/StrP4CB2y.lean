import Solutions.Sigma15.StoW
import StoreB
import SetCB4y
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneP4CB2y
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finP4/row/P4CB2y.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨182, #[(117, 6, 0), (117, 6, 6150)], (include_str "/tmp/sigma15-native/finP4/row/P4CB2y.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept false SetCB4y.Z SetCB4y.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF false T SetCB4y.Z SetCB4y.E SetCB4y.o 1048576 K B L
end SigmaFifteen.Sto.OneP4CB2y
