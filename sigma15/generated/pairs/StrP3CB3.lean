import Solutions.Sigma15.StoW
import StoreB
import SetCB4
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneP3CB3
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finP3/row/P3CB3.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨185, #[(135, 2, 0), (116, 21, 2050), (116, 21, 23575), (116, 2, 45100), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (50, 2, 47150), (50, 2, 49200)], (include_str "/tmp/sigma15-native/finP3/row/P3CB3.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept true SetCB4.Z SetCB4.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF true T SetCB4.Z SetCB4.E SetCB4.o 1048576 K B L
end SigmaFifteen.Sto.OneP3CB3
