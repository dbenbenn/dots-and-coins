import Solutions.Sigma15.StoW
import StoreB
import SetBB4
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneQ5BB3
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finP5/row/Q5BB3.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨109, #[(50, 2, 0), (50, 2, 2050)], (include_str "/tmp/sigma15-native/finP5/row/Q5BB3.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept false SetBB4.Z SetBB4.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF false T SetBB4.Z SetBB4.E SetBB4.o 1048576 K B L
end SigmaFifteen.Sto.OneQ5BB3
