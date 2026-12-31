import Solutions.Sigma15.StoW
import StoreB
import SetBA1x
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OnesU1
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/hot7/row/sU1.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨70, #[(8, 6, 0), (8, 6, 6150)], (include_str "/tmp/sigma15-native/hot7/row/sU1.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept false SetBA1x.Z SetBA1x.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF false T SetBA1x.Z SetBA1x.E SetBA1x.o 1048576 K B L
end SigmaFifteen.Sto.OnesU1
