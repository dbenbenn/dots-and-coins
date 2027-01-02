import Solutions.Sigma15.StoW
import StoreB
import SetCA4
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneCA4_34
open Data
@[noinline] def dat : Fil := rdF (include_str "/home/claude/jobs/sigma15-pairs-b/row/CA4_34.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨140, #[(6, 9, 0), (6, 10, 9225), (6, 10, 19475)], (include_str "/home/claude/jobs/sigma15-pairs-b/row/CA4_34.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept false SetCA4.Z SetCA4.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF false T SetCA4.Z SetCA4.E SetCA4.o 1048576 K B L
end SigmaFifteen.Sto.OneCA4_34
