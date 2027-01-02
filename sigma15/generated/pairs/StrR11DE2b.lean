import Solutions.Sigma15.StoW
import StoreB
import SetDE2
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneR11DE2b
open Data
@[noinline] def dat : Fil := rdF (include_str "/home/claude/jobs/sigma15-pairs-b7/row/R11DE2b.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨448, #[(435, 14, 0), (428, 22, 14350), (428, 23, 36900), (445, 7, 60475), (449, 4, 67650), (452, 2, 71750), (0, 0, 0), (441, 9, 73800), (441, 9, 83025), (448, 10, 92250), (449, 10, 102500), (0, 0, 0), (0, 0, 0), (0, 0, 0), (448, 9, 112750), (448, 16, 121975), (462, 2, 138375)], (include_str "/home/claude/jobs/sigma15-pairs-b7/row/R11DE2b.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept true SetDE2.Z SetDE2.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF true T SetDE2.Z SetDE2.E SetDE2.o 1048576 K B L
end SigmaFifteen.Sto.OneR11DE2b
