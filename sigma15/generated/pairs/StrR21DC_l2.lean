import Solutions.Sigma15.StoW
import StoreB
import SetDC3
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneR21DC_l2
open Data
@[noinline] def dat : Fil := rdF (include_str "/home/claude/jobs/sigma15-pairs-b11/row/R21DC_l2.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨435, #[(69, 2, 0), (69, 2, 2050), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (69, 2, 4100), (69, 2, 6150)], (include_str "/home/claude/jobs/sigma15-pairs-b11/row/R21DC_l2.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept false SetDC3.Z SetDC3.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF false T SetDC3.Z SetDC3.E SetDC3.o 1048576 K B L
end SigmaFifteen.Sto.OneR21DC_l2
