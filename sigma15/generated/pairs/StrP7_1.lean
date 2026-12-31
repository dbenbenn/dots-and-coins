import Solutions.Sigma15.StoW
import StoreB
import SetDE3
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneP7_1
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finP7/row/P7_1.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨477, #[(470, 2, 0), (470, 2, 2050), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (491, 1, 4100), (491, 2, 5125), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (491, 2, 7175), (491, 2, 9225), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (505, 2, 11275), (505, 2, 13325), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (539, 8, 15375), (539, 8, 23575)], (include_str "/tmp/sigma15-native/finP7/row/P7_1.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept true SetDE3.Z SetDE3.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF true T SetDE3.Z SetDE3.E SetDE3.o 1048576 K B L
end SigmaFifteen.Sto.OneP7_1
