import Solutions.Sigma15.StoW
import StoreB
import SetDC2
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneF6
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finE2/row/F6.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨367, #[(118, 2, 0), (118, 2, 2050), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (118, 2, 4100), (118, 2, 6150), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (118, 2, 8200), (118, 2, 10250), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (118, 2, 12300), (118, 2, 14350), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (118, 2, 16400), (118, 2, 18450)], (include_str "/tmp/sigma15-native/finE2/row/F6.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept false SetDC2.Z SetDC2.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF false T SetDC2.Z SetDC2.E SetDC2.o 1048576 K B L
end SigmaFifteen.Sto.OneF6
