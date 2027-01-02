import Solutions.Sigma15.StoW
import StoreB
import SetCB3
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneP9_5
open Data
@[noinline] def dat : Fil := rdF (include_str "/home/claude/jobs/sigma15-pairs-b6/row/P9_5.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨180, #[(66, 2, 0), (66, 2, 2050), (0, 0, 0), (0, 0, 0), (0, 0, 0), (18, 2, 4100), (18, 2, 6150)], (include_str "/home/claude/jobs/sigma15-pairs-b6/row/P9_5.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept true SetCB3.Z SetCB3.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF true T SetCB3.Z SetCB3.E SetCB3.o 1048576 K B L
end SigmaFifteen.Sto.OneP9_5
