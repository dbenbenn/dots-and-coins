import Solutions.Sigma15.StoW
import StoreB
import SetCC5
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneP4CC4
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finP4/row/P4CC4.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨265, #[(185, 2, 0), (185, 2, 2050)], (include_str "/tmp/sigma15-native/finP4/row/P4CC4.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept true SetCC5.Z SetCC5.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF true T SetCC5.Z SetCC5.E SetCC5.o 1048576 K B L
end SigmaFifteen.Sto.OneP4CC4
