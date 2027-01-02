import Solutions.Sigma15.StoW
import StoreB
import SetBA3
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneBA3_9
open Data
@[noinline] def dat : Fil := rdF (include_str "/home/claude/jobs/sigma15-pairs-b/row/BA3_9.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨17, #[(12, 6, 0), (12, 6, 6150), (12, 6, 12300), (12, 6, 18450), (12, 6, 24600), (12, 6, 30750), (14, 3, 36900), (14, 3, 39975), (15, 3, 43050), (15, 3, 46125), (16, 2, 49200), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (15, 3, 51250), (14, 4, 54325), (14, 4, 58425)], (include_str "/home/claude/jobs/sigma15-pairs-b/row/BA3_9.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept false SetBA3.Z SetBA3.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF false T SetBA3.Z SetBA3.E SetBA3.o 1048576 K B L
end SigmaFifteen.Sto.OneBA3_9
