import Solutions.Sigma15.StoW
import StoreB
import SetBB4
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneBB4_27
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finA/row/BB4_27.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨66, #[(66, 1, 0), (66, 2, 1025), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (65, 10, 3075), (65, 11, 13325), (74, 3, 24600), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (82, 1, 27675), (82, 2, 28700), (82, 3, 30750), (83, 3, 33825), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (74, 43, 36900), (74, 44, 80975), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (74, 49, 126075), (74, 50, 176300), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (109, 22, 227550), (109, 23, 250100), (63, 70, 273675), (63, 69, 345425), (63, 4, 416150), (64, 3, 420250), (115, 9, 423325), (115, 23, 432550), (82, 57, 456125), (82, 58, 514550), (122, 2, 574000)], (include_str "/tmp/sigma15-native/finA/row/BB4_27.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept false SetBB4.Z SetBB4.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF false T SetBB4.Z SetBB4.E SetBB4.o 1048576 K B L
end SigmaFifteen.Sto.OneBB4_27
