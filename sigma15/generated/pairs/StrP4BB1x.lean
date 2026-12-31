import Solutions.Sigma15.StoW
import StoreB
import SetBB3x
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneP4BB1x
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finP4/row/P4BB1x.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨69, #[(35, 2, 0), (35, 2, 2050), (0, 0, 0), (35, 2, 4100), (35, 2, 6150), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (64, 4, 8200), (64, 4, 12300), (0, 0, 0), (114, 2, 16400), (66, 50, 18450), (66, 2, 69700)], (include_str "/tmp/sigma15-native/finP4/row/P4BB1x.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept true SetBB3x.Z SetBB3x.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF true T SetBB3x.Z SetBB3x.E SetBB3x.o 1048576 K B L
end SigmaFifteen.Sto.OneP4BB1x
