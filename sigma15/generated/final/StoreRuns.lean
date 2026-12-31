import Solutions.Sigma15.StoI
set_option maxHeartbeats 0
set_option autoImplicit false
namespace SigmaFifteen.Sto.Data
def runsN : Array Nat := nat_files% "/home/claude/claude/disk42-search/fifteen-run/final/runs.bin" 0 1433976 1
@[noinline] def runs : List Tri.K.Rn := readRuns (bytesA 64 runsN[0]! 1433976 (ByteArray.emptyWithCapacity 1433976)) 105 0
end SigmaFifteen.Sto.Data
