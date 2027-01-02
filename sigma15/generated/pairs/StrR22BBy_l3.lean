import Solutions.Sigma15.StoW
import StoreB
import SetBB4y
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneR22BBy_l3
open Data
@[noinline] def dat : Fil := rdF (include_str "/home/claude/jobs/sigma15-pairs-b12/row/R22BBy_l3.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨134, #[(71, 2, 0), (71, 2, 2050)], (include_str "/home/claude/jobs/sigma15-pairs-b12/row/R22BBy_l3.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept false SetBB4y.Z SetBB4y.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF false T SetBB4y.Z SetBB4y.E SetBB4y.o 1048576 K B L
end SigmaFifteen.Sto.OneR22BBy_l3
