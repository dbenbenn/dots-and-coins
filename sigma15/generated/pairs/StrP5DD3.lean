import Solutions.Sigma15.StoW
import StoreB
import SetDD3
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneP5DD3
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finP5/row/P5DD3.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨386, #[(380, 2, 0), (378, 4, 2050), (378, 2, 6150), (387, 2, 8200), (387, 2, 10250), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (393, 2, 12300), (367, 36, 14350), (367, 36, 51250)], (include_str "/tmp/sigma15-native/finP5/row/P5DD3.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept true SetDD3.Z SetDD3.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF true T SetDD3.Z SetDD3.E SetDD3.o 1048576 K B L
end SigmaFifteen.Sto.OneP5DD3
