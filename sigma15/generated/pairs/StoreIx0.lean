import Solutions.Sigma15.StoR
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace SigmaFifteen.Sto.Data
def ixN : Array Nat := nat_files% "/tmp/sigma15-native/fin/ix.bin" 0 4096 147
@[noinline] def Ix0 : Array Nat := #[ixN.foldr (fun x a => a <<< 32768 + x) 0]
end SigmaFifteen.Sto.Data
