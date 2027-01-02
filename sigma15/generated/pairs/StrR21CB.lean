import Solutions.Sigma15.StoW
import StoreB
import SetCB4y
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneR21CB
open Data
@[noinline] def dat : Fil := rdF (include_str "/home/claude/jobs/sigma15-pairs-b11/row/R21CB.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨140, #[(70, 3, 0), (70, 3, 3075)], (include_str "/home/claude/jobs/sigma15-pairs-b11/row/R21CB.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept true SetCB4y.Z SetCB4y.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF true T SetCB4y.Z SetCB4y.E SetCB4y.o 1048576 K B L
end SigmaFifteen.Sto.OneR21CB
