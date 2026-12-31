import Solutions.Sigma15.StoW
import StoreB
import SetDE3
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OnePDE2a
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finP2/row/PDE2a.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨518, #[(414, 105, 0), (414, 106, 107625), (484, 37, 216275), (520, 2, 254200), (522, 1, 256250), (522, 2, 257275), (511, 14, 259325), (407, 119, 273675), (407, 120, 395650), (414, 114, 518650), (528, 1, 635500), (528, 2, 636525), (529, 2, 638575), (414, 118, 640625), (414, 119, 761575), (427, 107, 883550), (428, 107, 993225), (534, 2, 1102900), (535, 2, 1104950), (536, 2, 1107000), (537, 2, 1109050), (414, 126, 1111100), (414, 127, 1240250), (414, 128, 1370425), (541, 2, 1501625), (543, 1, 1503675), (543, 2, 1504700), (427, 119, 1506750), (427, 120, 1628725), (435, 113, 1751725), (547, 2, 1867550)], (include_str "/tmp/sigma15-native/finP2/row/PDE2a.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept true SetDE3.Z SetDE3.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF true T SetDE3.Z SetDE3.E SetDE3.o 1048576 K B L
end SigmaFifteen.Sto.OnePDE2a
