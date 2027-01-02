import Store
import StoreRuns1
import Solutions.Sigma15.StoI
set_option maxHeartbeats 0
namespace SigmaFifteen.Sto.Data
def certN : Array Nat := nat_files% "/home/claude/claude/disk42-search/fifteen/rotlat/run/cert.bin" 0 6935888 1
@[noinline] def cert : Tri.K.Inp := certOf (bytesA 64 certN[0]! 6935888 (ByteArray.emptyWithCapacity 6935888)) raw.Y raw.oT runs1
end SigmaFifteen.Sto.Data
