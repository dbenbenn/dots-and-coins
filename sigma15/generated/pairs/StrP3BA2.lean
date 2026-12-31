import Solutions.Sigma15.StoW
import StoreB
import SetBA3
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneP3BA2
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finP3/row/P3BA2.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨74, #[(10, 2, 0), (10, 2, 2050), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (16, 2, 4100), (16, 2, 6150), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (10, 2, 8200), (10, 2, 10250)], (include_str "/tmp/sigma15-native/finP3/row/P3BA2.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept true SetBA3.Z SetBA3.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF true T SetBA3.Z SetBA3.E SetBA3.o 1048576 K B L
end SigmaFifteen.Sto.OneP3BA2
