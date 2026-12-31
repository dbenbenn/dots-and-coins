import Solutions.Sigma15.StoW
import StoreB
import SetDC5
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneQ5DC3
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finP5/row/Q5DC3.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨469, #[(117, 4, 0), (117, 4, 4100), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (118, 3, 8200), (118, 3, 11275), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (119, 2, 14350), (119, 2, 16400), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (118, 3, 18450), (118, 3, 21525), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (121, 2, 24600), (121, 2, 26650), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (118, 2, 28700), (118, 2, 30750), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (69, 54, 32800), (69, 54, 88150), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (118, 2, 143500), (118, 2, 145550)], (include_str "/tmp/sigma15-native/finP5/row/Q5DC3.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept false SetDC5.Z SetDC5.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF false T SetDC5.Z SetDC5.E SetDC5.o 1048576 K B L
end SigmaFifteen.Sto.OneQ5DC3
