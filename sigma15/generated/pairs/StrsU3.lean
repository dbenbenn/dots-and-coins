import Solutions.Sigma15.StoW
import StoreB
import SetBB2z
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OnesU3
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/hot7/row/sU3.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨70, #[(69, 2, 0), (69, 3, 2050), (70, 2, 5125), (70, 2, 7175)], (include_str "/tmp/sigma15-native/hot7/row/sU3.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept false SetBB2z.Z SetBB2z.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF false T SetBB2z.Z SetBB2z.E SetBB2z.o 1048576 K B L
end SigmaFifteen.Sto.OnesU3
