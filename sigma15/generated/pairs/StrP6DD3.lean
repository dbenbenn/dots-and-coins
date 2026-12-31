import Solutions.Sigma15.StoW
import StoreB
import SetDD5
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneP6DD3
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finP6/row/P6DD3.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨402, #[(401, 2, 0), (401, 2, 2050), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (379, 2, 4100), (379, 2, 6150)], (include_str "/tmp/sigma15-native/finP6/row/P6DD3.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept false SetDD5.Z SetDD5.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF false T SetDD5.Z SetDD5.E SetDD5.o 1048576 K B L
end SigmaFifteen.Sto.OneP6DD3
