import Solutions.Sigma15.StoW
import StoreB
import SetBB1y
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneBB1y_13
open Data
@[noinline] def dat : Fil := rdF (include_str "/home/claude/jobs/sigma15-pairs-b/row/BB1y_13.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨75, #[(70, 2, 0), (67, 5, 2050), (67, 5, 7175), (67, 6, 12300), (67, 6, 18450), (67, 5, 24600), (67, 5, 29725), (67, 2, 34850), (67, 5, 36900), (67, 5, 42025), (67, 5, 47150), (67, 6, 52275), (67, 8, 58425), (67, 8, 66625), (67, 8, 74825), (67, 8, 83025), (67, 8, 91225), (67, 8, 99425), (67, 8, 107625), (67, 8, 115825), (67, 8, 124025), (67, 8, 132225), (67, 8, 140425), (67, 8, 148625), (67, 8, 156825), (67, 8, 165025), (67, 8, 173225), (67, 8, 181425), (67, 8, 189625), (67, 8, 197825), (67, 6, 206025), (67, 6, 212175), (67, 6, 218325), (67, 8, 224475), (67, 8, 232675), (67, 6, 240875), (67, 6, 247025), (67, 6, 253175), (67, 6, 259325), (67, 6, 265475), (67, 6, 271625), (67, 2, 277775), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (67, 2, 279825), (67, 56, 281875), (67, 56, 339275), (67, 55, 396675), (67, 56, 453050), (67, 56, 510450), (67, 55, 567850), (67, 55, 624225), (67, 55, 680600), (67, 55, 736975), (67, 55, 793350), (67, 55, 849725), (67, 56, 906100), (68, 55, 963500), (70, 53, 1019875), (70, 52, 1074200), (120, 2, 1127500), (67, 55, 1129550), (67, 55, 1185925)], (include_str "/home/claude/jobs/sigma15-pairs-b/row/BB1y_13.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept false SetBB1y.Z SetBB1y.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF false T SetBB1y.Z SetBB1y.E SetBB1y.o 1048576 K B L
end SigmaFifteen.Sto.OneBB1y_13
