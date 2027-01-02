import Solutions.Sigma15.StoW
import StoreB
import SetBB3x
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneBB3x_22
open Data
@[noinline] def dat : Fil := rdF (include_str "/home/claude/jobs/sigma15-pairs-b/row/BB3x_22.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨67, #[(62, 3, 0), (54, 11, 3075), (27, 41, 14350), (18, 50, 56375), (17, 47, 107625), (17, 44, 155800), (28, 21, 200900), (30, 19, 222425), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (27, 90, 241900), (25, 92, 334150), (23, 94, 428450), (23, 94, 524800), (27, 89, 621150), (27, 89, 712375)], (include_str "/home/claude/jobs/sigma15-pairs-b/row/BB3x_22.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept true SetBB3x.Z SetBB3x.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF true T SetBB3x.Z SetBB3x.E SetBB3x.o 1048576 K B L
end SigmaFifteen.Sto.OneBB3x_22
