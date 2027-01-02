import Solutions.Sigma15R.PrYp
import Solutions.Sigma15R.PrVp3
/-! # Pairs, program 3: the checker near z = 2 (program, no proofs)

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
/-- `spV` with the cover of the relatively nearest singular place -/
def spV3 (zwt pw cf : Float) (single : Bool) (b : Bv) (aw fl : Float) : Nat × (SigmaFifteen.FarR.OneB.I64 SigmaFifteen.FarR.Pair.BB × SigmaFifteen.FarR.OneB.I64 SigmaFifteen.FarR.Pair.BB) :=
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
    let rx := if dx < cf * ex then dx / ex else 1e9
    let rw := if dw < cf * ew && b.c2 - b.h2 ≤ 0 then dw / ew else 1e9
    let ry := if !single && dy < cf * e then dy / e else 1e9
    if rx < 1e8 && rx ≤ rw && rx ≤ ry then (4, let l := nearL x1 x2; (toI l.1, toI l.2))
    else if rw < 1e8 && rw ≤ ry then (6, let l := nearL w1 w2; (toI l.1, toI l.2))
    else if ry < 1e8 && ew > ex then (if Float.ofInt b.h2 * 3.141592653589793 * z > Float.ofInt b.h3 then 2 else 3, default)
    else if ry < 1e8 then (5, let l := nearL (x1 - w1) (x2 - w2); (toI l.1, toI l.2))
    else (spF zwt pw single bx, default)
  | _ => spV zwt pw cf single b aw fl
/-- a polar box of `w` that sticks out of the z cell in part, with `ρ`'s half width above a quarter of the cell -/
def wOut (z0 z1 : Int) (b : Bv) : Bool :=
  match b.k with
  | .wp .. => let f := b.fm z0 z1
      decide (b.h3 > 4 * (z1 - z0)) && f.Z.ok && (decide (4 * f.Z.lo.z < z0) || decide (z1 < 4 * f.Z.hi.z)) &&
        !(decide (4 * f.Z.hi.z < z0) || decide (z1 < 4 * f.Z.lo.z))
  | _ => false
/-- **the heuristic of program 3** -/
def spY3 (bp0 bp1 : Pp.BP) (z0 z1 : Int) (single : Bool) (tol : Float) (b : Bv) : Nat × (I64 BB × I64 BB) :=
  let (aw, fl) := awZ bp0 z0 z1 b
  let (k, l) := spV3 1.0 0.5 2.0 single b aw fl
  let k := if wOut z0 z1 b then 3 else k
  ((if k < 4 && (match b.k with | .cart => true | _ => false) && ((b.c3 - 8589934592).natAbs < 12884902 || zspread bp0 bp1 z0 z1 b > 0.15) then probe bp0 bp1 z0 z1 single tol b k else k), l)

section
variable (Pf : Array Act → Pos → TM → Prop) (H : ∀ A, Rules A (Pf A)) (h0 : ∀ A, Pf A p0 (TM.cst TM.zz))
/-- **the test of one box, program 3** -/
def boxY3 (bp0 bp1 : Pp.BP) (z0 z1 : Int) (single : Bool) (tol : Float) (b : Bv) : Bool :=
  P3.boxV Pf H h0 bp0 bp1 z0 z1 single tol b
/-- **the recursion of program 3**, with the heuristic `spY3` -/
def chkY3 (bp0 bp1 : Pp.BP) (z0 z1 : Int) (single : Bool) (tol : Float) (n d : Nat) (b : Bv) : Bool :=
  P3.chkV Pf H h0 bp0 bp1 z0 z1 single tol (fun b => (spY3 bp0 bp1 z0 z1 single tol b).1) (fun b => (spY3 bp0 bp1 z0 z1 single tol b).2) n d b
end
end Z
end SigmaFifteen.FarR.Pair
