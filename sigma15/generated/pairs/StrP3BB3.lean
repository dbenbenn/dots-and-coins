import Solutions.Sigma15.StoW
import StoreB
import SetBB4
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneP3BB3
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finP3/row/P3BB3.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨81, #[(81, 1, 0), (81, 2, 1025), (52, 2, 3075), (52, 31, 5125), (81, 2, 36900), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (50, 2, 38950), (50, 2, 41000), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (75, 2, 43050), (75, 2, 45100), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (64, 53, 47150), (64, 53, 101475), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (81, 2, 155800), (81, 2, 157850), (0, 0, 0), (0, 0, 0), (0, 0, 0), (130, 2, 159900), (122, 10, 161950), (111, 13, 172200), (111, 26, 185525), (136, 2, 212175)], (include_str "/tmp/sigma15-native/finP3/row/P3BB3.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept true SetBB4.Z SetBB4.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF true T SetBB4.Z SetBB4.E SetBB4.o 1048576 K B L
end SigmaFifteen.Sto.OneP3BB3
