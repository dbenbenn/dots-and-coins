import Solutions.Sigma15.StoW
import StoreB
import SetDD5
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneDD5_56
open Data
@[noinline] def dat : Fil := rdF (include_str "/home/claude/jobs/sigma15-pairs-b3/row/DD5_56.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨354, #[(353, 2, 0), (353, 3, 2050), (356, 1, 5125), (356, 2, 6150), (356, 3, 8200), (357, 3, 11275), (357, 4, 14350), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (359, 8, 18450), (354, 14, 26650), (354, 15, 41000), (355, 13, 56375), (355, 13, 69700), (357, 2, 83025), (0, 0, 0), (359, 2, 85075), (359, 2, 87125), (0, 0, 0), (0, 0, 0), (0, 0, 0), (367, 12, 89175), (367, 13, 101475), (366, 15, 114800), (366, 16, 130175), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (378, 3, 146575), (356, 32, 149650), (356, 32, 182450), (380, 2, 215250)], (include_str "/home/claude/jobs/sigma15-pairs-b3/row/DD5_56.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept false SetDD5.Z SetDD5.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF false T SetDD5.Z SetDD5.E SetDD5.o 1048576 K B L
end SigmaFifteen.Sto.OneDD5_56
