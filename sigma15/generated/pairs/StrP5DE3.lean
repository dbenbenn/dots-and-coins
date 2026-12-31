import Solutions.Sigma15.StoW
import StoreB
import SetDE3
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneP5DE3
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finP5/row/P5DE3.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨414, #[(407, 2, 0), (407, 2, 2050), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (407, 2, 4100), (407, 2, 6150), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (436, 1, 8200), (436, 2, 9225)], (include_str "/tmp/sigma15-native/finP5/row/P5DE3.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept false SetDE3.Z SetDE3.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF false T SetDE3.Z SetDE3.E SetDE3.o 1048576 K B L
end SigmaFifteen.Sto.OneP5DE3
