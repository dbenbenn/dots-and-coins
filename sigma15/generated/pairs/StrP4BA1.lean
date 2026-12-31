import Solutions.Sigma15.StoW
import StoreB
import SetBA2
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneP4BA1
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finP4/row/P4BA1.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨76, #[(10, 2, 0), (10, 2, 2050)], (include_str "/tmp/sigma15-native/finP4/row/P4BA1.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept true SetBA2.Z SetBA2.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF true T SetBA2.Z SetBA2.E SetBA2.o 1048576 K B L
end SigmaFifteen.Sto.OneP4BA1
