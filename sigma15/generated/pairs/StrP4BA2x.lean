import Solutions.Sigma15.StoW
import StoreB
import SetBA3x
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneP4BA2x
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finP4/row/P4BA2x.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨69, #[(2, 9, 0), (2, 9, 9225), (0, 0, 0), (10, 3, 18450), (10, 3, 21525)], (include_str "/tmp/sigma15-native/finP4/row/P4BA2x.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept true SetBA3x.Z SetBA3x.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF true T SetBA3x.Z SetBA3x.E SetBA3x.o 1048576 K B L
end SigmaFifteen.Sto.OneP4BA2x
