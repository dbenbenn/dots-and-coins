import Solutions.Sigma15.StoW
import StoreB
import SetBB4z
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneBB4z_30
open Data
@[noinline] def dat : Fil := rdF (include_str "/home/claude/jobs/sigma15-pairs-b/row/BB4z_30.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨67, #[(67, 1, 0), (67, 2, 1025), (67, 3, 3075), (67, 4, 6150), (69, 3, 10250), (67, 6, 13325), (67, 7, 19475), (67, 8, 26650), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (67, 51, 34850), (67, 52, 87125), (67, 53, 140425), (67, 54, 194750), (71, 51, 250100), (71, 52, 302375)], (include_str "/home/claude/jobs/sigma15-pairs-b/row/BB4z_30.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept false SetBB4z.Z SetBB4z.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF false T SetBB4z.Z SetBB4z.E SetBB4z.o 1048576 K B L
end SigmaFifteen.Sto.OneBB4z_30
