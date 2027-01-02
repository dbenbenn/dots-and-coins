import Solutions.Sigma15.StoW
import StoreB
import SetDD3
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneR22DD_l2
open Data
@[noinline] def dat : Fil := rdF (include_str "/home/claude/jobs/sigma15-pairs-b12/row/R22DD_l2.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨435, #[(379, 3, 0), (379, 3, 3075)], (include_str "/home/claude/jobs/sigma15-pairs-b12/row/R22DD_l2.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept true SetDD3.Z SetDD3.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF true T SetDD3.Z SetDD3.E SetDD3.o 1048576 K B L
end SigmaFifteen.Sto.OneR22DD_l2
