import Solutions.Sigma15.StoW
import StoreB
import SetBB4x
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneP5BB3x
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finP5/row/P5BB3x.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨69, #[(64, 2, 0), (64, 2, 2050)], (include_str "/tmp/sigma15-native/finP5/row/P5BB3x.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept false SetBB4x.Z SetBB4x.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF false T SetBB4x.Z SetBB4x.E SetBB4x.o 1048576 K B L
end SigmaFifteen.Sto.OneP5BB3x
