import Solutions.Sigma15.StoW
import StoreB
import SetCA3
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneP6CA2
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finP6/row/P6CA2.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨386, #[(14, 4, 0), (13, 5, 4100), (13, 5, 9225), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (12, 6, 14350), (12, 6, 20500), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (13, 4, 26650), (13, 5, 30750), (15, 3, 35875), (16, 2, 38950)], (include_str "/tmp/sigma15-native/finP6/row/P6CA2.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept false SetCA3.Z SetCA3.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF false T SetCA3.Z SetCA3.E SetCA3.o 1048576 K B L
end SigmaFifteen.Sto.OneP6CA2
