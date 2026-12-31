import Solutions.Sigma15.StoW
import StoreB
import SetDC4
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneR17DCx_l2
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finP17/row/R17DCx_l2.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨356, #[(69, 2, 0), (69, 2, 2050), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (69, 2, 4100), (69, 2, 6150), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (69, 4, 8200), (69, 4, 12300), (71, 2, 16400), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (71, 49, 18450), (71, 49, 68675), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (71, 2, 118900), (71, 2, 120950), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (71, 2, 123000), (71, 2, 125050)], (include_str "/tmp/sigma15-native/finP17/row/R17DCx_l2.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept false SetDC4.Z SetDC4.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF false T SetDC4.Z SetDC4.E SetDC4.o 1048576 K B L
end SigmaFifteen.Sto.OneR17DCx_l2
