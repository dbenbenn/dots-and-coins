import Solutions.Sigma15.StoW
import StoreB
import SetDE2
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneR11DE2a
open Data
@[noinline] def dat : Fil := rdF (include_str "/home/claude/jobs/sigma15-pairs-b7/row/R11DE2a.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨421, #[(407, 15, 0), (407, 16, 15375), (407, 17, 31775), (0, 0, 0), (0, 0, 0), (0, 0, 0), (414, 8, 49200), (414, 9, 57400), (414, 10, 66625), (422, 2, 76875), (0, 0, 0), (0, 0, 0), (0, 0, 0), (428, 2, 78925), (421, 10, 80975), (421, 10, 91225), (429, 2, 101475), (429, 2, 103525), (0, 0, 0), (0, 0, 0), (428, 8, 105575), (428, 15, 113775), (428, 15, 129150), (428, 2, 144525)], (include_str "/home/claude/jobs/sigma15-pairs-b7/row/R11DE2a.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept true SetDE2.Z SetDE2.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF true T SetDE2.Z SetDE2.E SetDE2.o 1048576 K B L
end SigmaFifteen.Sto.OneR11DE2a
