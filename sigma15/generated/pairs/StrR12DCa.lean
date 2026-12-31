import Solutions.Sigma15.StoW
import StoreB
import SetDC3
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneR12DCa
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finP12/row/R12DCa.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨355, #[(71, 172, 0), (69, 174, 176300), (69, 52, 354650), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (69, 246, 407950), (69, 246, 660100), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (69, 71, 912250), (69, 74, 985025), (118, 25, 1060875), (118, 3, 1086500), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (68, 70, 1089575), (68, 70, 1161325), (71, 50, 1233075), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (69, 71, 1284325), (69, 71, 1357100), (71, 2, 1429875), (71, 2, 1431925), (0, 0, 0), (0, 0, 0), (0, 0, 0), (69, 6, 1433975), (69, 6, 1440125), (69, 5, 1446275), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (71, 49, 1451400), (71, 49, 1501625), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (71, 2, 1551850), (71, 4, 1553900), (71, 72, 1558000), (71, 72, 1631800), (0, 0, 0), (0, 0, 0), (0, 0, 0), (119, 17, 1705600), (69, 196, 1723025), (69, 196, 1923925), (73, 2, 2124825)], (include_str "/tmp/sigma15-native/finP12/row/R12DCa.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept false SetDC3.Z SetDC3.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF false T SetDC3.Z SetDC3.E SetDC3.o 1048576 K B L
end SigmaFifteen.Sto.OneR12DCa
