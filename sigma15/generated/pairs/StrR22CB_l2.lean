import Solutions.Sigma15.StoW
import StoreB
import SetCB4y
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneR22CB_l2
open Data
@[noinline] def dat : Fil := rdF (include_str "/home/claude/jobs/sigma15-pairs-b12/row/R22CB_l2.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨141, #[(71, 3, 0), (71, 4, 3075), (71, 4, 7175)], (include_str "/home/claude/jobs/sigma15-pairs-b12/row/R22CB_l2.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept true SetCB4y.Z SetCB4y.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF true T SetCB4y.Z SetCB4y.E SetCB4y.o 1048576 K B L
end SigmaFifteen.Sto.OneR22CB_l2
