import Solutions.Sigma15.StoW
import StoreB
import SetDD4
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneR22DDb_l2
open Data
@[noinline] def dat : Fil := rdF (include_str "/home/claude/jobs/sigma15-pairs-b12/row/R22DDb_l2.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨385, #[(385, 1, 0), (385, 2, 1025)], (include_str "/home/claude/jobs/sigma15-pairs-b12/row/R22DDb_l2.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept false SetDD4.Z SetDD4.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF false T SetDD4.Z SetDD4.E SetDD4.o 1048576 K B L
end SigmaFifteen.Sto.OneR22DDb_l2
