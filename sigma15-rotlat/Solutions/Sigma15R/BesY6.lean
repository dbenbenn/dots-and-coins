import Solutions.Sigma15R.BesX6
import Solutions.Sigma15R.BesY
import Solutions.Sigma15R.PrYx
/-! # Pairs: soundness of `chkY6z`, `chkY6xz` -/
set_option autoImplicit false
namespace SigmaFifteen.Bes.Q
open SigmaFifteen.FarR SigmaFifteen.FarR.Pair SigmaFifteen.FarR.Pair.Z
theorem chkY6z_sound : ChkSound chkY6z := ckTry_sound (by
  intro _ _ _ _ h0 h1 _ _ h2 h3 _ _ _ _ _ hb _ _ _ hin a b c d e f g; exact chkY6_sound OneB.Sm.cosOK h0 h1 h2 h3 hb hin a b c d e f g) 15 0
theorem chkY6xz_sound : ChkSound chkY6xz := ckTry_sound (by
  intro _ _ _ _ h0 h1 _ _ h2 h3 _ _ _ _ _ hb _ _ _ hin a b c d e f g; exact chkY6x_sound OneB.Sm.cosOK h0 h1 h2 h3 hb hin a b c d e f g) 15 0
end SigmaFifteen.Bes.Q
#print axioms SigmaFifteen.Bes.Q.chkY6z_sound
#print axioms SigmaFifteen.Bes.Q.chkY6xz_sound
