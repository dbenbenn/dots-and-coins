import Solutions.Sigma15.StoW
import StoreB
import SetA03
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.Onecorner4
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finP27/row/corner4.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨0, #[(0, 1, 0), (0, 2, 1025)], (include_str "/tmp/sigma15-native/finP27/row/corner4.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept false SetA03.Z SetA03.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF false T SetA03.Z SetA03.E SetA03.o 1048576 K B L
end SigmaFifteen.Sto.Onecorner4
