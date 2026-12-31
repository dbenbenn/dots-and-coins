import Solutions.Sigma15.StoW
import StoreB
import SetCB2
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneR11CB2
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finP11/row/R11CB2.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨142, #[(63, 2, 0), (63, 2, 2050)], (include_str "/tmp/sigma15-native/finP11/row/R11CB2.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept true SetCB2.Z SetCB2.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF true T SetCB2.Z SetCB2.E SetCB2.o 1048576 K B L
end SigmaFifteen.Sto.OneR11CB2
