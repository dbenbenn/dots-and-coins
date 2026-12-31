import Solutions.Sigma15.StoW
import StoreB
import SetDC3
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneR12DCa_l3
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finP12/row/R12DCa_l3.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨400, #[(118, 3, 0), (118, 3, 3075), (119, 2, 6150), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (118, 2, 8200), (118, 2, 10250)], (include_str "/tmp/sigma15-native/finP12/row/R12DCa_l3.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept false SetDC3.Z SetDC3.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF false T SetDC3.Z SetDC3.E SetDC3.o 1048576 K B L
end SigmaFifteen.Sto.OneR12DCa_l3
