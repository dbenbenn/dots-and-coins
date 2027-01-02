import Solutions.Sigma15.StoW
import StoreB
import SetDE2
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneR17DE2b
open Data
@[noinline] def dat : Fil := rdF (include_str "/home/claude/jobs/sigma15-pairs-b8/row/R17DE2b.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨476, #[(428, 2, 0), (428, 2, 2050), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (416, 2, 4100), (416, 2, 6150), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (421, 2, 8200), (407, 16, 10250), (407, 16, 26650), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (422, 2, 43050), (422, 2, 45100), (0, 0, 0), (0, 0, 0), (0, 0, 0), (408, 14, 47150), (408, 14, 61500), (414, 2, 75850), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (448, 2, 77900), (443, 7, 79950), (443, 2, 87125), (408, 23, 89175), (408, 23, 112750), (0, 0, 0), (420, 2, 136325), (420, 30, 138375), (448, 2, 169125), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (457, 2, 171175), (457, 2, 173225), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (476, 2, 175275), (476, 2, 177325)], (include_str "/home/claude/jobs/sigma15-pairs-b8/row/R17DE2b.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept true SetDE2.Z SetDE2.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF true T SetDE2.Z SetDE2.E SetDE2.o 1048576 K B L
end SigmaFifteen.Sto.OneR17DE2b
