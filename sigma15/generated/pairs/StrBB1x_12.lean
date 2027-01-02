import Solutions.Sigma15.StoW
import StoreB
import SetBB1x
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneBB1x_12
open Data
@[noinline] def dat : Fil := rdF (include_str "/home/claude/jobs/sigma15-pairs-b/row/BB1x_12.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨67, #[(17, 49, 0), (17, 49, 50225), (17, 49, 100450), (17, 51, 150675), (17, 51, 202950), (18, 48, 255225), (29, 22, 304425), (29, 22, 326975), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (17, 95, 349525), (17, 95, 446900), (19, 91, 544275), (17, 100, 637550), (17, 100, 740050), (30, 80, 842550)], (include_str "/home/claude/jobs/sigma15-pairs-b/row/BB1x_12.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept false SetBB1x.Z SetBB1x.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF false T SetBB1x.Z SetBB1x.E SetBB1x.o 1048576 K B L
end SigmaFifteen.Sto.OneBB1x_12
