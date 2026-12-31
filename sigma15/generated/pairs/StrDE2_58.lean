import Solutions.Sigma15.StoW
import StoreB
import SetDE2
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneDE2_58
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finD2/row/DE2_58.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨473, #[(420, 54, 0), (404, 71, 55350), (404, 72, 128125), (404, 73, 201925), (404, 74, 276750), (404, 75, 352600), (404, 76, 429475), (404, 77, 507375), (404, 78, 586300), (404, 79, 666250), (404, 80, 747225), (404, 81, 829225), (404, 82, 912250), (404, 83, 996300), (404, 84, 1081375), (404, 85, 1167475), (404, 86, 1254600), (404, 87, 1342750), (404, 88, 1431925), (404, 89, 1522125), (404, 90, 1613350), (404, 91, 1705600), (404, 92, 1798875), (404, 93, 1893175), (404, 94, 1988500), (404, 95, 2084850), (404, 96, 2182225), (404, 97, 2280625), (404, 98, 2380050), (404, 99, 2480500), (404, 100, 2581975), (404, 101, 2684475), (404, 102, 2788000), (404, 103, 2892550), (404, 104, 2998125), (404, 105, 3104725), (404, 106, 3212350), (404, 107, 3321000), (404, 108, 3430675), (404, 109, 3541375), (404, 110, 3653100), (404, 111, 3765850), (404, 112, 3879625), (404, 113, 3994425), (404, 114, 4110250), (404, 115, 4227100)], (include_str "/tmp/sigma15-native/finD2/row/DE2_58.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept true SetDE2.Z SetDE2.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF true T SetDE2.Z SetDE2.E SetDE2.o 1048576 K B L
end SigmaFifteen.Sto.OneDE2_58
