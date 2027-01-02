import Solutions.Sigma15.StoW
import StoreB
import SetDE2
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneDE2_59
open Data
@[noinline] def dat : Fil := rdF (include_str "/home/claude/jobs/sigma15-pairs-b/row/DE2_59.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨518, #[(404, 115, 0), (404, 116, 117875), (404, 117, 236775), (404, 118, 356700), (404, 119, 477650), (404, 120, 599625), (404, 121, 722625), (404, 122, 846650), (404, 123, 971700), (404, 124, 1097775), (404, 125, 1224875), (404, 126, 1353000), (404, 127, 1482150), (404, 128, 1612325), (404, 129, 1743525), (404, 130, 1875750), (404, 131, 2009000), (404, 132, 2143275), (404, 133, 2278575), (404, 134, 2414900), (404, 135, 2552250), (404, 136, 2690625), (404, 137, 2830025), (404, 138, 2970450), (404, 139, 3111900), (404, 140, 3254375), (404, 141, 3397875), (404, 142, 3542400), (404, 143, 3687950), (404, 144, 3834525), (404, 145, 3982125)], (include_str "/home/claude/jobs/sigma15-pairs-b/row/DE2_59.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept true SetDE2.Z SetDE2.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF true T SetDE2.Z SetDE2.E SetDE2.o 1048576 K B L
end SigmaFifteen.Sto.OneDE2_59
