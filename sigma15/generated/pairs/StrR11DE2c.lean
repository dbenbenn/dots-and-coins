import Solutions.Sigma15.StoW
import StoreB
import SetDE2
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneR11DE2c
open Data
@[noinline] def dat : Fil := rdF (include_str "/home/claude/jobs/sigma15-pairs-b7/row/R11DE2c.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨463, #[(463, 1, 0), (463, 2, 1025), (464, 2, 3075), (0, 0, 0), (0, 0, 0), (0, 0, 0), (455, 15, 5125), (455, 16, 20500), (457, 15, 36900), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (470, 2, 52275), (470, 2, 54325), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (483, 2, 56375), (483, 2, 58425), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (484, 2, 60475), (484, 2, 62525), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (505, 2, 64575), (505, 2, 66625), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (498, 2, 68675), (498, 2, 70725), (498, 2, 72775), (0, 0, 0), (0, 0, 0), (435, 3, 74825), (435, 3, 77900), (435, 2, 80975), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (519, 2, 83025), (519, 2, 85075), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (524, 2, 87125), (524, 10, 89175), (532, 2, 99425), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (452, 2, 101475), (429, 25, 103525), (429, 14, 129150)], (include_str "/home/claude/jobs/sigma15-pairs-b7/row/R11DE2c.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept true SetDE2.Z SetDE2.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF true T SetDE2.Z SetDE2.E SetDE2.o 1048576 K B L
end SigmaFifteen.Sto.OneR11DE2c
