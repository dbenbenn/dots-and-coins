import Solutions.Sigma15.StoW
import StoreB
import SetBB3z
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneBB3z_24
open Data
@[noinline] def dat : Fil := rdF (include_str "/home/claude/jobs/sigma15-pairs-b/row/BB3z_24.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨71, #[(67, 3, 0), (67, 3, 3075), (70, 2, 6150), (70, 2, 8200), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (69, 4, 10250), (69, 4, 14350), (71, 2, 18450), (71, 50, 20500), (68, 54, 71750), (68, 54, 127100)], (include_str "/home/claude/jobs/sigma15-pairs-b/row/BB3z_24.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept false SetBB3z.Z SetBB3z.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF false T SetBB3z.Z SetBB3z.E SetBB3z.o 1048576 K B L
end SigmaFifteen.Sto.OneBB3z_24
