import Solutions.Sigma15R.OneSumI
import Solutions.Sigma15R.OneSumDat
/-! # One far partner: runs: cosines, data -/
set_option autoImplicit false
namespace SigmaFifteen.FarR.OneB.Sm
theorem cos_all : (List.range 65537).all tabCh = true := by native_decide
theorem cosOK : CosOK := fun j hj => List.all_eq_true.1 cos_all j (List.mem_range.2 hj)
theorem okS : PS.os.all Orb.ok = true := by native_decide
theorem cS_eq : c0S = PS.c0 * 4096 := by native_decide
theorem lS_eq : grp (serL PS.os) = lS := by native_decide
theorem okB : PB.os.all Orb.ok = true := by native_decide
theorem cB_eq : c0B = PB.c0 * 4096 := by native_decide
theorem lB_eq : grp (serL PB.os) = lB := by native_decide
end SigmaFifteen.FarR.OneB.Sm
