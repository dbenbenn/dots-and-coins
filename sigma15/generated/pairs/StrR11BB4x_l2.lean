import Solutions.Sigma15.StoW
import StoreB
import SetBB4x
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneR11BB4x_l2
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finP11/row/R11BB4x_l2.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨69, #[(17, 3, 0), (17, 3, 3075)], (include_str "/tmp/sigma15-native/finP11/row/R11BB4x_l2.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept true SetBB4x.Z SetBB4x.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF true T SetBB4x.Z SetBB4x.E SetBB4x.o 1048576 K B L
end SigmaFifteen.Sto.OneR11BB4x_l2
