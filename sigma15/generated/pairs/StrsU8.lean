import Solutions.Sigma15.StoW
import StoreB
import SetBA1
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OnesU8
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/hot7/row/sU8.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨49, #[(8, 2, 0), (8, 2, 2050)], (include_str "/tmp/sigma15-native/hot7/row/sU8.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept false SetBA1.Z SetBA1.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF false T SetBA1.Z SetBA1.E SetBA1.o 1048576 K B L
end SigmaFifteen.Sto.OnesU8
