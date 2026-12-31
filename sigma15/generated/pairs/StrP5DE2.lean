import Solutions.Sigma15.StoW
import StoreB
import SetDE3
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneP5DE2
open Data
@[noinline] def dat : Fil := rdF (include_str "/tmp/sigma15-native/finP5/row/P5DE2.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨476, #[(469, 8, 0), (463, 15, 8200), (463, 2, 23575), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (469, 15, 25625), (469, 16, 41000), (484, 2, 57400), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (483, 2, 59450), (483, 9, 61500), (490, 2, 70725), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (483, 15, 72775), (483, 16, 88150), (491, 2, 104550), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (427, 78, 106600), (427, 79, 186550), (504, 2, 267525), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (497, 15, 269575), (497, 16, 284950), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (504, 14, 301350), (436, 83, 315700), (436, 2, 400775), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (441, 2, 402825), (441, 2, 404875), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (531, 2, 406925), (531, 2, 408975)], (include_str "/tmp/sigma15-native/finP5/row/P5DE2.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept true SetDE3.Z SetDE3.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF true T SetDE3.Z SetDE3.E SetDE3.o 1048576 K B L
end SigmaFifteen.Sto.OneP5DE2
