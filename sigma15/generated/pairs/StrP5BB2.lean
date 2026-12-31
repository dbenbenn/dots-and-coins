import Solutions.Sigma15.StoW
import StoreB
import SetBB3
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneP5BB2
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finP5/row/P5BB2.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨116, #[(88, 3, 0), (88, 3, 3075), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (78, 2, 6150), (78, 2, 8200)], (include_str "/tmp/sigma15-native/finP5/row/P5BB2.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept true SetBB3.Z SetBB3.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF true T SetBB3.Z SetBB3.E SetBB3.o 1048576 K B L
end SigmaFifteen.Sto.OneP5BB2
