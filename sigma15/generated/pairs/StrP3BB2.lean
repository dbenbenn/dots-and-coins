import Solutions.Sigma15.StoW
import StoreB
import SetBB3
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneP3BB2
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finP3/row/P3BB2.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨76, #[(76, 1, 0), (76, 2, 1025), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (50, 2, 3075), (50, 2, 5125), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (63, 49, 7175), (63, 49, 57400), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (133, 1, 107625), (133, 2, 108650)], (include_str "/tmp/sigma15-native/finP3/row/P3BB2.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept true SetBB3.Z SetBB3.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF true T SetBB3.Z SetBB3.E SetBB3.o 1048576 K B L
end SigmaFifteen.Sto.OneP3BB2
