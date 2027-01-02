import Solutions.Sigma15R.BesTp
import Solutions.Sigma15R.PrYu
/-! # Pairs: a checker with a cut at `z = 2` (program, no Mathlib)

For a z cell with 2 inside: a root that is refused is tried again as two boxes, `z ≤ 2` and `z ≥ 2`. The nodes and the ends `z0 z1` of the cell stay the same. Soundness: `BesY`. -/
set_option autoImplicit false
namespace SigmaFifteen.Bes.Q
open SigmaFifteen.FarR SigmaFifteen.FarR.Pair SigmaFifteen.FarR.Pair.Z
open SigmaFifteen.FarR.OneB (I64)

/-- the checker `ck`, and if it refuses, `ck` on the parts below and above `z = 2` (unit `2^-32`) -/
def ckCut (ck : Chk) : Chk := fun Pf H h0 bp0 bp1 z0 z1 single tol n d b =>
  ck Pf H h0 bp0 bp1 z0 z1 single tol n d b ||
    (let lo := b.c3 - b.h3; let hi := b.c3 + b.h3; let m : Int := 8589934592
     let c := (lo + m) / 2; let h := (m - lo) / 2; let c' := (m + hi) / 2; let h' := (hi - m) / 2
     decide (2 * c = lo + m) && decide (2 * h = m - lo) && decide (2 * c' = m + hi) && decide (2 * h' = hi - m) &&
     ck Pf H h0 bp0 bp1 z0 z1 single tol n d { b with c3 := c, h3 := h } && ck Pf H h0 bp0 bp1 z0 z1 single tol n d { b with c3 := c', h3 := h' })
/-- the checker with the cut; if it refuses, the box is halved in `x1`, `x2`, `psi` in turn (at most `m` times) and each half chooses again -/
def ckTry (ck : Chk) : Nat → Nat → Chk
  | 0, _ => ckCut ck
  | m + 1, v => fun Pf H h0 bp0 bp1 z0 z1 single tol n d b =>
    ckCut ck Pf H h0 bp0 bp1 z0 z1 single tol n d b ||
      (let p := b.halves (v % 3); ckTry ck m (v + 1) Pf H h0 bp0 bp1 z0 z1 single tol n d p.1 && ckTry ck m (v + 1) Pf H h0 bp0 bp1 z0 z1 single tol n d p.2)
/-- program 5 with the cut, chosen again in up to 15 halvings -/
def chkY5z : Chk := ckTry (fun Pf H h0 bp0 bp1 z0 z1 single tol n d b => chkY5 Pf H h0 bp0 bp1 z0 z1 single tol n d b) 15 0
end SigmaFifteen.Bes.Q
