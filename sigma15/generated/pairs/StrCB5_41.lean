import Solutions.Sigma15.StoW
import StoreB
import SetCB5
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneCB5_41
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finA/row/CB5_41.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨141, #[(24, 116, 0), (24, 116, 118900), (74, 50, 237800), (74, 50, 289050), (74, 4, 340300), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (138, 2, 344400), (138, 2, 346450)], (include_str "/tmp/sigma15-native/finA/row/CB5_41.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept false SetCB5.Z SetCB5.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF false T SetCB5.Z SetCB5.E SetCB5.o 1048576 K B L
end SigmaFifteen.Sto.OneCB5_41
