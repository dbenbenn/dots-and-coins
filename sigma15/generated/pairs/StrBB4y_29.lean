import Solutions.Sigma15.StoW
import StoreB
import SetBB4y
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneBB4y_29
open Data
@[noinline] def dat : Fil := rdF (include_str "/home/claude/jobs/sigma15-pairs-b/row/BB4y_29.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨74, #[(67, 8, 0), (67, 8, 8200), (68, 7, 16400), (69, 5, 23575), (69, 5, 28700), (0, 0, 0), (69, 6, 33825), (69, 6, 39975), (69, 6, 46125), (68, 7, 52275), (68, 7, 59450), (69, 6, 66625), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (69, 6, 72775), (69, 6, 78925), (69, 6, 85075), (72, 3, 91225), (72, 3, 94300), (0, 0, 0), (68, 7, 97375), (68, 7, 104550), (68, 7, 111725), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (68, 55, 118900), (68, 55, 175275), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (72, 3, 231650), (69, 52, 234725), (69, 54, 288025), (69, 54, 343375), (69, 54, 398725), (72, 2, 454075), (72, 2, 456125), (67, 56, 458175), (67, 56, 515575), (67, 56, 572975), (69, 54, 630375), (118, 2, 685725)], (include_str "/home/claude/jobs/sigma15-pairs-b/row/BB4y_29.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept false SetBB4y.Z SetBB4y.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF false T SetBB4y.Z SetBB4y.E SetBB4y.o 1048576 K B L
end SigmaFifteen.Sto.OneBB4y_29
