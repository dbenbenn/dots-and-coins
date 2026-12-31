import Solutions.Sigma15.StoW
import StoreB
import SetAA3
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneAA3_4
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finA/row/AA3_4.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨5, #[(0, 6, 0), (0, 7, 6150), (0, 8, 13325), (0, 9, 21525), (0, 10, 30750), (0, 11, 41000), (4, 8, 52275), (5, 8, 60475), (7, 7, 68675), (7, 8, 75850), (9, 7, 84050), (10, 7, 91225), (10, 8, 98400)], (include_str "/tmp/sigma15-native/finA/row/AA3_4.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept false SetAA3.Z SetAA3.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF false T SetAA3.Z SetAA3.E SetAA3.o 1048576 K B L
end SigmaFifteen.Sto.OneAA3_4
