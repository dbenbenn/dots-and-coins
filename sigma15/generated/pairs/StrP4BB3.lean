import Solutions.Sigma15.StoW
import StoreB
import SetBB4
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneP4BB3
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finP4/row/P4BB3.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨116, #[(65, 2, 0), (65, 2, 2050), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (114, 2, 4100), (114, 2, 6150)], (include_str "/tmp/sigma15-native/finP4/row/P4BB3.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept true SetBB4.Z SetBB4.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF true T SetBB4.Z SetBB4.E SetBB4.o 1048576 K B L
end SigmaFifteen.Sto.OneP4BB3
