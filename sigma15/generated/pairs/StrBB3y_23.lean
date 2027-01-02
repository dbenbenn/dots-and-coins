import Solutions.Sigma15.StoW
import StoreB
import SetBB3y
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneBB3y_23
open Data
@[noinline] def dat : Fil := rdF (include_str "/home/claude/jobs/sigma15-pairs-b/row/BB3y_23.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨75, #[(71, 2, 0), (71, 4, 2050), (73, 2, 6150), (69, 6, 8200), (69, 5, 14350), (71, 3, 19475), (69, 6, 22550), (68, 7, 28700), (68, 5, 35875), (68, 5, 41000), (68, 7, 46125), (69, 6, 53300), (69, 6, 59450), (69, 6, 65600), (69, 6, 71750), (69, 5, 77900), (0, 0, 0), (0, 0, 0), (0, 0, 0), (72, 2, 83025), (72, 2, 85075), (72, 2, 87125), (0, 0, 0), (72, 3, 89175), (72, 3, 92250), (69, 5, 95325), (69, 5, 100450), (69, 5, 105575), (69, 2, 110700), (0, 0, 0), (69, 5, 112750), (69, 6, 117875), (69, 6, 124025), (73, 2, 130175), (0, 0, 0), (0, 0, 0), (69, 6, 132225), (69, 6, 138375), (69, 6, 144525), (69, 6, 150675), (69, 6, 156825), (67, 6, 162975), (67, 6, 169125), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (70, 52, 175275), (70, 52, 228575), (69, 52, 281875), (69, 52, 335175), (69, 6, 388475), (72, 49, 394625), (69, 52, 444850), (69, 51, 498150), (69, 51, 550425), (118, 3, 602700), (71, 50, 605775), (69, 52, 657025), (69, 52, 710325), (67, 54, 763625), (67, 54, 818975), (71, 52, 874325), (68, 55, 927625), (68, 55, 984000), (117, 6, 1040375)], (include_str "/home/claude/jobs/sigma15-pairs-b/row/BB3y_23.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept false SetBB3y.Z SetBB3y.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF false T SetBB3y.Z SetBB3y.E SetBB3y.o 1048576 K B L
end SigmaFifteen.Sto.OneBB3y_23
