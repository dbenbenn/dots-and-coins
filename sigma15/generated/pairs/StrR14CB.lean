import Solutions.Sigma15.StoW
import StoreB
import SetCB4
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneR14CB
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finP14/row/R14CB.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨180, #[(116, 2, 0), (116, 2, 2050)], (include_str "/tmp/sigma15-native/finP14/row/R14CB.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept true SetCB4.Z SetCB4.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF true T SetCB4.Z SetCB4.E SetCB4.o 1048576 K B L
end SigmaFifteen.Sto.OneR14CB
