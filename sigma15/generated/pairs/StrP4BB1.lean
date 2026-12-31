import Solutions.Sigma15.StoW
import StoreB
import SetBB2
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneP4BB1
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finP4/row/P4BB1.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨65, #[(21, 2, 0), (21, 2, 2050), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (35, 2, 4100), (35, 2, 6150)], (include_str "/tmp/sigma15-native/finP4/row/P4BB1.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept true SetBB2.Z SetBB2.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF true T SetBB2.Z SetBB2.E SetBB2.o 1048576 K B L
end SigmaFifteen.Sto.OneP4BB1
