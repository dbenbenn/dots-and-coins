import Solutions.Sigma15.StoW
import StoreB
import SetDE3
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneP9_2
open Data
@[noinline] def dat : Fil := rdF (include_str "/home/claude/jobs/sigma15-pairs-b6/row/P9_2.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨477, #[(477, 1, 0), (477, 2, 1025), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (484, 2, 3075), (484, 2, 5125), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (441, 2, 7175), (441, 2, 9225)], (include_str "/home/claude/jobs/sigma15-pairs-b6/row/P9_2.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept true SetDE3.Z SetDE3.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF true T SetDE3.Z SetDE3.E SetDE3.o 1048576 K B L
end SigmaFifteen.Sto.OneP9_2
