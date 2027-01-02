import Solutions.Sigma15R.OneSemO
import Solutions.Sigma15R.OneAvg
import Solutions.Sigma15R.OneBvP
import Solutions.Sigma15R.OneSum
/-! # Part B: the one-partner sums `s3`, `nb` are bounded by the Bessel series -/
set_option autoImplicit false
namespace SigmaFifteen.FarR.OneB
open SigmaFourteen SigmaFifteen

/-- **`s3 r ≤ ser1 c0S lS r`** for all `r > 0` -/
theorem s3_le : ∀ r, 0 < r → s3 r ≤ ser1 (Sm.c0S / 2 ^ (24 + 8)) (Bes.toR 8 Sm.lS) r :=
  Sm.s3_le_ser sym_FS avg_FS (boxOK_S ivS_box) (coneOK_S ivS_cone)

/-- **`nb r ≤ ser1 c0B lB r`** for all `r > 0` -/
theorem nb_le : ∀ r, 0 < r → nb r ≤ ser1 (Sm.c0B / 2 ^ (24 + 8)) (Bes.toR 8 Sm.lB) r :=
  Sm.nb_le_ser sym_FB avg_FB boxOK_FB coneOK_FB
end SigmaFifteen.FarR.OneB
#print axioms SigmaFifteen.FarR.OneB.s3_le
#print axioms SigmaFifteen.FarR.OneB.nb_le
