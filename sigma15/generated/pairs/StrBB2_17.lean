import Solutions.Sigma15.StoW
import StoreB
import SetBB2
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneBB2_17
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finA/row/BB2_17.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨133, #[(132, 2, 0), (132, 3, 2050), (132, 4, 5125), (133, 4, 9225), (133, 4, 13325), (134, 3, 17425), (134, 3, 20500)], (include_str "/tmp/sigma15-native/finA/row/BB2_17.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept false SetBB2.Z SetBB2.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF false T SetBB2.Z SetBB2.E SetBB2.o 1048576 K B L
end SigmaFifteen.Sto.OneBB2_17
