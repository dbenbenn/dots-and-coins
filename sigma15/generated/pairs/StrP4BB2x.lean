import Solutions.Sigma15.StoW
import StoreB
import SetBB3x
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneP4BB2x
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finP4/row/P4BB2x.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨119, #[(51, 2, 0), (51, 2, 2050)], (include_str "/tmp/sigma15-native/finP4/row/P4BB2x.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept false SetBB3x.Z SetBB3x.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF false T SetBB3x.Z SetBB3x.E SetBB3x.o 1048576 K B L
end SigmaFifteen.Sto.OneP4BB2x
