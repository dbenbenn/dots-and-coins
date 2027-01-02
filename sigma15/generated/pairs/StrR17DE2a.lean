import Solutions.Sigma15.StoW
import StoreB
import SetDE2
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneR17DE2a
open Data
@[noinline] def dat : Fil := rdF (include_str "/home/claude/jobs/sigma15-pairs-b8/row/R17DE2a.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨414, #[(408, 2, 0), (408, 2, 2050), (416, 1, 4100), (416, 2, 5125), (0, 0, 0), (0, 0, 0), (408, 2, 7175), (408, 2, 9225), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (421, 2, 11275), (421, 2, 13325), (408, 2, 15375), (408, 2, 17425), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (421, 2, 19475), (421, 2, 21525), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (407, 2, 23575), (407, 2, 25625), (408, 2, 27675), (408, 2, 29725), (0, 0, 0), (0, 0, 0), (0, 0, 0), (407, 44, 31775), (407, 44, 76875), (449, 4, 121975), (450, 3, 126075), (450, 2, 129150), (0, 0, 0), (0, 0, 0), (408, 2, 131200), (408, 51, 133250), (457, 2, 185525), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (421, 2, 187575), (414, 9, 189625), (414, 9, 198850), (429, 2, 208075), (429, 2, 210125)], (include_str "/home/claude/jobs/sigma15-pairs-b8/row/R17DE2a.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept false SetDE2.Z SetDE2.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF false T SetDE2.Z SetDE2.E SetDE2.o 1048576 K B L
end SigmaFifteen.Sto.OneR17DE2a
