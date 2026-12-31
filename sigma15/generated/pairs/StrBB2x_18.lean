import Solutions.Sigma15.StoW
import StoreB
import SetBB2x
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneBB2x_18
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finA/row/BB2x_18.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨67, #[(65, 2, 0), (48, 20, 2050), (29, 39, 22550), (29, 31, 62525), (28, 40, 94300), (28, 40, 135300), (28, 20, 176300), (28, 20, 196800), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (20, 96, 217300), (17, 99, 315700), (17, 93, 417175), (17, 101, 512500), (17, 101, 616025), (17, 91, 719550)], (include_str "/tmp/sigma15-native/finA/row/BB2x_18.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept false SetBB2x.Z SetBB2x.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF false T SetBB2x.Z SetBB2x.E SetBB2x.o 1048576 K B L
end SigmaFifteen.Sto.OneBB2x_18
