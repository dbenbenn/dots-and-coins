import Solutions.Sigma15.StoW
import StoreB
import SetBA1x
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneBA1x_6
open Data
@[noinline] def dat : Fil := rdF (include_str "/home/claude/jobs/sigma15-pairs-b/row/BA1x_6.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨67, #[(0, 2, 0), (0, 18, 2050), (0, 18, 20500), (0, 18, 38950), (0, 18, 57400), (0, 18, 75850), (0, 2, 94300), (0, 2, 96350), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 18, 98400), (0, 18, 116850), (1, 17, 135300), (0, 18, 152725), (0, 18, 171175), (0, 18, 189625)], (include_str "/home/claude/jobs/sigma15-pairs-b/row/BA1x_6.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept false SetBA1x.Z SetBA1x.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF false T SetBA1x.Z SetBA1x.E SetBA1x.o 1048576 K B L
end SigmaFifteen.Sto.OneBA1x_6
