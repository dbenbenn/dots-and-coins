import Solutions.Sigma15.StoW
import StoreB
import SetDD5
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneP7_10
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finP7/row/P7_10.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨388, #[(388, 1, 0), (388, 2, 1025), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (402, 2, 3075), (402, 2, 5125)], (include_str "/tmp/sigma15-native/finP7/row/P7_10.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept true SetDD5.Z SetDD5.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF true T SetDD5.Z SetDD5.E SetDD5.o 1048576 K B L
end SigmaFifteen.Sto.OneP7_10
