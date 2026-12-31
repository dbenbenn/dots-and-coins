import Solutions.Sigma15.StoW
import StoreB
import SetBB4y
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneP4BB3y
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finP4/row/P4BB3y.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨78, #[(72, 2, 0), (72, 2, 2050), (0, 0, 0), (69, 2, 4100), (69, 2, 6150), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (69, 2, 8200), (69, 2, 10250), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (69, 2, 12300), (69, 2, 14350), (0, 0, 0), (0, 0, 0), (0, 0, 0), (69, 4, 16400), (69, 4, 20500), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (120, 2, 24600), (120, 2, 26650), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (69, 2, 28700), (69, 2, 30750), (71, 2, 32800), (71, 2, 34850)], (include_str "/tmp/sigma15-native/finP4/row/P4BB3y.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept false SetBB4y.Z SetBB4y.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF false T SetBB4y.Z SetBB4y.E SetBB4y.o 1048576 K B L
end SigmaFifteen.Sto.OneP4BB3y
