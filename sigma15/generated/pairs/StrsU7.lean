import Solutions.Sigma15.StoW
import StoreB
import SetCB2y
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OnesU7
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/hot7/row/sU7.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨212, #[(70, 2, 0), (70, 2, 2050)], (include_str "/tmp/sigma15-native/hot7/row/sU7.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept false SetCB2y.Z SetCB2y.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF false T SetCB2y.Z SetCB2y.E SetCB2y.o 1048576 K B L
end SigmaFifteen.Sto.OnesU7
