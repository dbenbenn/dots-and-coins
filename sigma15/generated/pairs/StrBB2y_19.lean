import Solutions.Sigma15.StoW
import StoreB
import SetBB2y
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneBB2y_19
open Data
@[noinline] def dat : Fil := rdF (include_str "/home/claude/jobs/sigma15-pairs-b/row/BB2y_19.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨74, #[(70, 2, 0), (67, 5, 2050), (67, 6, 7175), (68, 5, 13325), (71, 4, 18450), (73, 2, 22550), (71, 4, 24600), (68, 5, 28700), (68, 2, 33825), (0, 0, 0), (71, 2, 35875), (71, 2, 37925), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (73, 2, 39975), (73, 2, 42025), (0, 0, 0), (0, 0, 0), (69, 2, 44075), (69, 2, 46125), (0, 0, 0), (73, 2, 48175), (71, 4, 50225), (71, 2, 54325), (72, 3, 56375), (72, 3, 59450), (73, 2, 62525), (69, 5, 64575), (69, 5, 69700), (0, 0, 0), (0, 0, 0), (0, 0, 0), (68, 2, 74825), (68, 2, 76875), (68, 2, 78925), (68, 5, 80975), (71, 2, 86100), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (72, 2, 88150), (67, 56, 90200), (67, 56, 147600), (117, 6, 205000), (73, 50, 211150), (71, 52, 262400), (71, 52, 315700), (71, 52, 369000), (71, 52, 422300), (68, 54, 475600), (68, 55, 530950), (67, 56, 587325), (67, 53, 644725), (117, 3, 699050), (70, 52, 702125), (67, 55, 755425), (67, 54, 811800), (69, 52, 867150)], (include_str "/home/claude/jobs/sigma15-pairs-b/row/BB2y_19.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept false SetBB2y.Z SetBB2y.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF false T SetBB2y.Z SetBB2y.E SetBB2y.o 1048576 K B L
end SigmaFifteen.Sto.OneBB2y_19
