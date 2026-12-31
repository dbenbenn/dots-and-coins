import Solutions.Sigma15.StoW
import StoreB
import SetBB3
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneR11BB3
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finP11/row/R11BB3.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨122, #[(83, 3, 0), (83, 3, 3075), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (74, 44, 6150), (74, 44, 51250)], (include_str "/tmp/sigma15-native/finP11/row/R11BB3.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept true SetBB3.Z SetBB3.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF true T SetBB3.Z SetBB3.E SetBB3.o 1048576 K B L
end SigmaFifteen.Sto.OneR11BB3
