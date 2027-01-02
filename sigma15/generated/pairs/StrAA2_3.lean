import Solutions.Sigma15.StoW
import StoreB
import SetAA2
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneAA2_3
open Data
@[noinline] def dat : Fil := rdF (include_str "/home/claude/jobs/sigma15-pairs-b/row/AA2_3.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨10, #[(0, 5, 0), (0, 6, 5125), (0, 8, 11275), (0, 14, 19475), (0, 14, 33825), (0, 11, 48175), (0, 11, 59450), (0, 11, 70725)], (include_str "/home/claude/jobs/sigma15-pairs-b/row/AA2_3.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept false SetAA2.Z SetAA2.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF false T SetAA2.Z SetAA2.E SetAA2.o 1048576 K B L
end SigmaFifteen.Sto.OneAA2_3
