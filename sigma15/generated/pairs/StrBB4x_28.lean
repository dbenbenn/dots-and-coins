import Solutions.Sigma15.StoW
import StoreB
import SetBB4x
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneBB4x_28
open Data
@[noinline] def dat : Fil := rdF (include_str "/home/claude/jobs/sigma15-pairs-b/row/BB4x_28.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨67, #[(66, 2, 0), (50, 18, 2050), (17, 50, 20500), (17, 48, 71750), (19, 43, 120950), (17, 51, 165025), (17, 51, 217300), (17, 51, 269575), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (59, 59, 321850), (48, 70, 382325), (48, 70, 454075), (48, 70, 525825), (59, 59, 597575), (59, 59, 658050)], (include_str "/home/claude/jobs/sigma15-pairs-b/row/BB4x_28.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept true SetBB4x.Z SetBB4x.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF true T SetBB4x.Z SetBB4x.E SetBB4x.o 1048576 K B L
end SigmaFifteen.Sto.OneBB4x_28
