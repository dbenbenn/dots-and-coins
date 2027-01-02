import Solutions.Sigma15R.PrZp
/-! # Pairs: the heuristic for the z cells near z = 2 (program, no proofs)

`spY` has the type and the split codes of `Z.spZ`; the only change: in a Cartesian box the cover of `x` around a lattice point
(code 4) is tried BEFORE the cover of `w` (code 6). Reason: a root with `x` next to a lattice corner and `w` next to `(2,0)` was covered
by polar boxes of `w` first, inside which `x` stays Cartesian at the lattice point and the bound never shrinks (E 1.997..1.99763,
root (0, 255, 127)). The heuristic only steers the recursion; soundness does not depend on it. -/
set_option autoImplicit false
namespace SigmaFifteen.FarR.Pair
open SigmaFifteen.FarR.OneB (I64)
open SigmaFifteen.FarR.OneB.I64
open TM
namespace Z
/-- `spV` with the cover of `x` before the cover of `w` -/
def spVY (zwt pw cf : Float) (single : Bool) (b : Bv) (aw fl : Float) : Nat × (SigmaFifteen.FarR.OneB.I64 SigmaFifteen.FarR.Pair.BB × SigmaFifteen.FarR.OneB.I64 SigmaFifteen.FarR.Pair.BB) :=
  match b.k with
  | .cart =>
    let bx : Bx := ⟨b.c0, b.h0, b.c1, b.h1, b.c2, b.h2, b.c3, b.h3⟩
    let x1 := Float.ofInt b.c0 * sc; let x2 := Float.ofInt b.c1 * sc; let v := Float.ofInt b.c2 * sc * 3.141592653589793; let z := Float.ofInt b.c3 * sc
    let e := (Float.ofInt b.h0 + Float.ofInt b.h1 * 1.7320508075688772 + Float.ofInt b.h2 * 3.141592653589793 * z + Float.ofInt b.h3) * sc
    let w1 := z * v.cos; let w2 := z * v.sin / 1.7320508075688772
    let dx := dl x1 x2; let dy := dl (x1 - w1) (x2 - w2)
    let toI := fun (f : Float) => cl30 (f * 67108864).round.toInt64
    let dw := dl w1 w2
    let ex := (Float.ofInt b.h0 + Float.ofInt b.h1 * 1.7320508075688772) * sc
    let ew := (Float.ofInt b.h2 * 3.141592653589793 * z + Float.ofInt b.h3) * sc
    if dx < cf * ex then (4, let l := nearL x1 x2; (toI l.1, toI l.2))
    else if dw < cf * ew then (6, let l := nearL w1 w2; (toI l.1, toI l.2))
    else if !single && dy < cf * e && ew > ex then (if Float.ofInt b.h2 * 3.141592653589793 * z > Float.ofInt b.h3 then 2 else 3, default)
    else if !single && dy < cf * e then (5, let l := nearL (x1 - w1) (x2 - w2); (toI l.1, toI l.2))
    else (spF zwt pw single bx, default)
  | _ => spV zwt pw cf single b aw fl
/-- **the heuristic near z = 2**: as `spZ`, with `spVY` in place of `spV` -/
def spY (bp0 bp1 : Pp.BP) (z0 z1 : Int) (single : Bool) (tol : Float) (b : Bv) : Nat × (I64 BB × I64 BB) :=
  let (aw, fl) := awZ bp0 z0 z1 b
  let (k, l) := spVY 1.0 0.5 2.0 single b aw fl
  ((if k < 4 && (match b.k with | .cart => true | _ => false) && ((b.c3 - 8589934592).natAbs < 12884902 || zspread bp0 bp1 z0 z1 b > 0.15) then probe bp0 bp1 z0 z1 single tol b k else k), l)
end Z
end SigmaFifteen.FarR.Pair
