import Solutions.Sigma15.StoW
import StoreB
import SetCA4
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneR21CA
open Data
@[noinline] def dat : Fil := rdF (include_str "/home/claude/jobs/sigma15-pairs-b11/row/R21CA.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨429, #[(16, 2, 0), (16, 2, 2050), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (16, 2, 4100), (16, 2, 6150)], (include_str "/home/claude/jobs/sigma15-pairs-b11/row/R21CA.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept false SetCA4.Z SetCA4.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF false T SetCA4.Z SetCA4.E SetCA4.o 1048576 K B L
end SigmaFifteen.Sto.OneR21CA
