import Solutions.Sigma15R.BesX
import Solutions.Sigma15R.PrYw
/-! # Pairs: program 6 (z split of polar boxes of `x - w`) with the cut at `z = 2` and the halvings of `BesX` (program, no Mathlib) -/
set_option autoImplicit false
namespace SigmaFifteen.Bes.Q
open SigmaFifteen.FarR SigmaFifteen.FarR.Pair SigmaFifteen.FarR.Pair.Z
/-- `chkY6`, and on refusal the cut and the halvings -/
def chkY6z : Chk := ckTry (fun Pf H h0 bp0 bp1 z0 z1 single tol n d b => chkY6 Pf H h0 bp0 bp1 z0 z1 single tol n d b) 15 0
/-- the same with `chkY6x` -/
def chkY6xz : Chk := ckTry (fun Pf H h0 bp0 bp1 z0 z1 single tol n d b => chkY6x Pf H h0 bp0 bp1 z0 z1 single tol n d b) 15 0
end SigmaFifteen.Bes.Q
