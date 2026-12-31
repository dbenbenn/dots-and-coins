import Solutions.Sigma15.StoW
import StoreB
import SetBB4
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneBB4_26
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finA/row/BB4_26.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨48, #[(22, 27, 0), (22, 28, 27675), (24, 27, 56375), (24, 28, 84050), (48, 5, 112750), (48, 6, 117875), (48, 7, 124025), (48, 8, 131200), (51, 5, 139400), (50, 6, 144525), (50, 7, 150675), (48, 12, 157850), (48, 13, 170150), (48, 10, 183475), (50, 8, 193725), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (50, 2, 201925), (48, 4, 203975), (48, 4, 208075), (50, 2, 212175), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (58, 4, 214225), (58, 4, 218325), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (25, 39, 222425), (25, 40, 262400), (62, 3, 303400), (63, 2, 306475), (0, 0, 0), (0, 0, 0), (0, 0, 0), (58, 4, 308525), (58, 4, 312625)], (include_str "/tmp/sigma15-native/finA/row/BB4_26.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept false SetBB4.Z SetBB4.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF false T SetBB4.Z SetBB4.E SetBB4.o 1048576 K B L
end SigmaFifteen.Sto.OneBB4_26
