import Solutions.Sigma15R.PrYp
import Solutions.Sigma15R.PrVp3
import Solutions.Sigma15R.PrYq
/-! # Pairs, program 4: program 3's box test and recursion with the heuristic `spY4` (program, no proofs)

As `PrYq` (program 3), with one change in the heuristic: the cover of `x` is triggered while `dx < cx ex` with `cx = 16` in place of 2
(the polar boxes around a lattice point of `x` bound the pair terms much more tightly than Cartesian boxes at distances up to about .1).
The rest of this header is that of `PrYq`:

`boxY3`, `chkY3`: the box test and the recursion of program 3 (`P3.boxV`, `P3.chkV`: the cut hint of `mkPar` from the lower end of `N`,
see `rotlat/C/chain3.py`), with the heuristic `spY3` built in. `spY3` has the type and the split codes of `Z.spZ`. Changes against `spY`:
- in a Cartesian box, of the covers that apply (x: `dx < 2 ex`; w: `dw < 2 ew` and the box reaches `ψ = 0`; x - w: `dy < 2 e`) the one whose
  lattice point is nearest relative to the widths (`d / width`) is taken (before: x, then w, then x - w);
- a polar box of `w` that sticks out of the z cell in part is split in `ρ` while `ρ`'s half width exceeds a quarter of the cell.
The heuristic only steers the recursion; soundness does not depend on it. -/
set_option autoImplicit false
namespace SigmaFifteen.FarR.Pair
open SigmaFifteen.FarR.OneB (I64)
open SigmaFifteen.FarR.OneB.I64
open TM
namespace Z
/-- `spV3` with the trigger of the `x` cover `dx < cx ex` -/
def spV4 (zwt pw cf cx : Float) (single : Bool) (b : Bv) (aw fl : Float) : Nat × (SigmaFifteen.FarR.OneB.I64 SigmaFifteen.FarR.Pair.BB × SigmaFifteen.FarR.OneB.I64 SigmaFifteen.FarR.Pair.BB) :=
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
    let rx := if dx < cx * ex then dx / ex else 1e9
    let rw := if dw < cf * ew && b.c2 - b.h2 ≤ 0 then dw / ew else 1e9
    let ry := if !single && dy < cf * e then dy / e else 1e9
    if rx < 1e8 && rx ≤ rw && rx ≤ ry then (4, let l := nearL x1 x2; (toI l.1, toI l.2))
    else if rw < 1e8 && rw ≤ ry then (6, let l := nearL w1 w2; (toI l.1, toI l.2))
    else if ry < 1e8 && ew > ex then (if Float.ofInt b.h2 * 3.141592653589793 * z > Float.ofInt b.h3 then 2 else 3, default)
    else if ry < 1e8 then (5, let l := nearL (x1 - w1) (x2 - w2); (toI l.1, toI l.2))
    else (spF zwt pw single bx, default)
  | _ => spV zwt pw cf single b aw fl
/-- **the heuristic of program 4** -/
def spY4 (bp0 bp1 : Pp.BP) (z0 z1 : Int) (single : Bool) (tol : Float) (b : Bv) : Nat × (I64 BB × I64 BB) :=
  let (aw, fl) := awZ bp0 z0 z1 b
  let (k, l) := spV4 1.0 0.5 2.0 16.0 single b aw fl
  let k := if wOut z0 z1 b then 3 else k
  ((if k < 4 && (match b.k with | .cart => true | _ => false) && ((b.c3 - 8589934592).natAbs < 12884902 || zspread bp0 bp1 z0 z1 b > 0.15) then probe bp0 bp1 z0 z1 single tol b k else k), l)

section
variable (Pf : Array Act → Pos → TM → Prop) (H : ∀ A, Rules A (Pf A)) (h0 : ∀ A, Pf A p0 (TM.cst TM.zz))
/-- **the test of one box, program 4** (that of program 3) -/
def boxY4 (bp0 bp1 : Pp.BP) (z0 z1 : Int) (single : Bool) (tol : Float) (b : Bv) : Bool :=
  P3.boxV Pf H h0 bp0 bp1 z0 z1 single tol b
/-- **the recursion of program 4**: that of program 3 with the heuristic `spY4` -/
def chkY4 (bp0 bp1 : Pp.BP) (z0 z1 : Int) (single : Bool) (tol : Float) (n d : Nat) (b : Bv) : Bool :=
  P3.chkV Pf H h0 bp0 bp1 z0 z1 single tol (fun b => (spY4 bp0 bp1 z0 z1 single tol b).1) (fun b => (spY4 bp0 bp1 z0 z1 single tol b).2) n d b
end
end Z
end SigmaFifteen.FarR.Pair
