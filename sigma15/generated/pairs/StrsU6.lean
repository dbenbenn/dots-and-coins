import Solutions.Sigma15.StoW
import StoreB
import SetBB1
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OnesU6
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/hot7/row/sU6.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨108, #[(20, 2, 0), (20, 2, 2050), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (20, 2, 4100), (20, 2, 6150)], (include_str "/tmp/sigma15-native/hot7/row/sU6.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept false SetBB1.Z SetBB1.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF false T SetBB1.Z SetBB1.E SetBB1.o 1048576 K B L
end SigmaFifteen.Sto.OnesU6
