import Solutions.Sigma15.StoW
import StoreB
import SetCB3
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneP7_16
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finP7/row/P7_16.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨185, #[(17, 2, 0), (17, 2, 2050), (17, 2, 4100), (17, 2, 6150)], (include_str "/tmp/sigma15-native/finP7/row/P7_16.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept true SetCB3.Z SetCB3.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF true T SetCB3.Z SetCB3.E SetCB3.o 1048576 K B L
end SigmaFifteen.Sto.OneP7_16
