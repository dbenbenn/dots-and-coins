import Solutions.Sigma15.StoW
import StoreB
import SetDC3
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneR17DC_l2
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finP17/row/R17DC_l2.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨449, #[(71, 2, 0), (71, 2, 2050), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (71, 2, 4100), (71, 2, 6150), (71, 2, 8200), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (69, 2, 10250), (69, 2, 12300)], (include_str "/tmp/sigma15-native/finP17/row/R17DC_l2.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept false SetDC3.Z SetDC3.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF false T SetDC3.Z SetDC3.E SetDC3.o 1048576 K B L
end SigmaFifteen.Sto.OneR17DC_l2
