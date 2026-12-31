import Solutions.Sigma15.StoW
import StoreB
import SetDE3
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OnePDE3a
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finP1/row/PDE3a.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨428, #[(427, 2, 0), (427, 3, 2050), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (427, 2, 5125), (427, 9, 7175), (427, 10, 16400), (435, 2, 26650), (0, 0, 0), (0, 0, 0), (0, 0, 0), (427, 15, 28700), (427, 16, 44075), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (434, 9, 60475), (434, 9, 69700), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (455, 1, 78925), (455, 2, 79950), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (462, 1, 82000), (462, 2, 83025), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (462, 2, 85075), (462, 2, 87125), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (462, 2, 89175), (462, 2, 91225), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (476, 2, 93275), (476, 2, 95325), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (490, 1, 97375), (490, 2, 98400), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (490, 2, 100450), (490, 2, 102500), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (525, 1, 104550), (525, 2, 105575)], (include_str "/tmp/sigma15-native/finP1/row/PDE3a.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept false SetDE3.Z SetDE3.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF false T SetDE3.Z SetDE3.E SetDE3.o 1048576 K B L
end SigmaFifteen.Sto.OnePDE3a
