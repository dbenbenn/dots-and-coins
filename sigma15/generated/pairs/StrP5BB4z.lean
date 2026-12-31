import Solutions.Sigma15.StoW
import StoreB
import SetBB4z
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneP5BB4z
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finP5/row/P5BB4z.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨69, #[(67, 2, 0), (67, 2, 2050), (0, 0, 0), (0, 0, 0), (69, 2, 4100), (69, 2, 6150)], (include_str "/tmp/sigma15-native/finP5/row/P5BB4z.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept true SetBB4z.Z SetBB4z.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF true T SetBB4z.Z SetBB4z.E SetBB4z.o 1048576 K B L
end SigmaFifteen.Sto.OneP5BB4z
