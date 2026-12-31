import Solutions.Sigma15.StoW
import StoreB
import SetBA2x
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneBA2x_8
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finA/row/BA2x_8.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨67, #[(0, 18, 0), (0, 18, 18450), (0, 13, 36900), (0, 13, 50225), (0, 17, 63550), (0, 17, 80975), (0, 13, 98400), (0, 13, 111725), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (7, 10, 125050), (7, 11, 135300), (7, 11, 146575), (7, 10, 157850), (6, 11, 168100), (6, 11, 179375)], (include_str "/tmp/sigma15-native/finA/row/BA2x_8.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept false SetBA2x.Z SetBA2x.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF false T SetBA2x.Z SetBA2x.E SetBA2x.o 1048576 K B L
end SigmaFifteen.Sto.OneBA2x_8
