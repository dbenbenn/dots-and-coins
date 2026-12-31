import Solutions.Sigma15.StoW
import StoreB
import SetCB2
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OnesU9
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/hot7/row/sU9.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨281, #[(49, 2, 0), (49, 2, 2050)], (include_str "/tmp/sigma15-native/hot7/row/sU9.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept false SetCB2.Z SetCB2.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF false T SetCB2.Z SetCB2.E SetCB2.o 1048576 K B L
end SigmaFifteen.Sto.OnesU9
