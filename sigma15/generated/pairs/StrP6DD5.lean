import Solutions.Sigma15.StoW
import StoreB
import SetDD5
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneP6DD5
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finP6/row/P6DD5.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨367, #[(355, 13, 0), (355, 14, 13325), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (367, 2, 27675), (367, 2, 29725), (380, 1, 31775), (380, 2, 32800), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (378, 2, 34850), (378, 10, 36900), (386, 2, 47150)], (include_str "/tmp/sigma15-native/finP6/row/P6DD5.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept true SetDD5.Z SetDD5.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF true T SetDD5.Z SetDD5.E SetDD5.o 1048576 K B L
end SigmaFifteen.Sto.OneP6DD5
