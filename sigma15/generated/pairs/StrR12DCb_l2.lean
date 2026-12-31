import Solutions.Sigma15.StoW
import StoreB
import SetDC3
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneR12DCb_l2
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finP12/row/R12DCb_l2.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨434, #[(71, 3, 0), (71, 50, 3075), (118, 3, 54325), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (71, 52, 57400), (71, 52, 110700), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (71, 2, 164000), (71, 2, 166050), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (71, 52, 168100), (71, 52, 221400), (118, 2, 274700), (118, 2, 276750), (0, 0, 0), (0, 0, 0), (0, 0, 0), (71, 2, 278800), (71, 2, 280850), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (118, 3, 282900), (118, 3, 285975), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (118, 2, 289050), (118, 3, 291100), (118, 3, 294175), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (118, 2, 297250), (118, 2, 299300)], (include_str "/tmp/sigma15-native/finP12/row/R12DCb_l2.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept false SetDC3.Z SetDC3.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF false T SetDC3.Z SetDC3.E SetDC3.o 1048576 K B L
end SigmaFifteen.Sto.OneR12DCb_l2
