import StoreRuns
import Solutions.Sigma15.StoS
set_option maxHeartbeats 0
set_option autoImplicit false
namespace SigmaFifteen.Sto.Data
def fixedN : Array Nat := nat_files% "/home/claude/claude/disk42-search/fifteen-run/final/runs1.bin" 0 546192 1
@[noinline] def fixed : List Tri.K.Rn := readRuns (bytesA 64 fixedN[0]! 546192 (ByteArray.emptyWithCapacity 546192)) 34 0
@[noinline] def runs1 : List Tri.K.Rn := ((((((((((((((((((((((((((((((((((runs).set 18 fixed[0]!).set 51 fixed[1]!).set 53 fixed[2]!).set 57 fixed[3]!).set 60 fixed[4]!).set 64 fixed[5]!).set 67 fixed[6]!).set 68 fixed[7]!).set 71 fixed[8]!).set 72 fixed[9]!).set 74 fixed[10]!).set 75 fixed[11]!).set 77 fixed[12]!).set 78 fixed[13]!).set 80 fixed[14]!).set 81 fixed[15]!).set 82 fixed[16]!).set 83 fixed[17]!).set 85 fixed[18]!).set 87 fixed[19]!).set 88 fixed[20]!).set 89 fixed[21]!).set 90 fixed[22]!).set 92 fixed[23]!).set 94 fixed[24]!).set 95 fixed[25]!).set 96 fixed[26]!).set 97 fixed[27]!).set 98 fixed[28]!).set 99 fixed[29]!).set 101 fixed[30]!).set 102 fixed[31]!).set 103 fixed[32]!).set 104 fixed[33]!
theorem get_set {l : List Tri.K.Rn} {i j : Nat} (h : j ≠ i) (a : Tri.K.Rn) : (l.set j a)[i]! = l[i]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne h]
end SigmaFifteen.Sto.Data
