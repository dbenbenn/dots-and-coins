import Solutions.Sigma15.StoW
import StoreB
import SetCB3
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneP4CB2
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finP4/row/P4CB2.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨180, #[(64, 2, 0), (64, 2, 2050), (66, 2, 4100), (66, 2, 6150), (0, 0, 0), (0, 0, 0), (111, 2, 8200), (111, 2, 10250)], (include_str "/tmp/sigma15-native/finP4/row/P4CB2.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept false SetCB3.Z SetCB3.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF false T SetCB3.Z SetCB3.E SetCB3.o 1048576 K B L
end SigmaFifteen.Sto.OneP4CB2
