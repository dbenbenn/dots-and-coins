import Solutions.Sigma15R.PrYu
/-! # Pairs, program 6: program 5 with a split in z of polar boxes of `x - w` (program, no proofs)

In a polar box of `x - w` (kind `yp`) near `x = w` the heuristics of programs 3 and 4 never split `z` (its weight is the half width alone), so
roots with `x` near `w` (slices 20 to 44 of the cells at z = 2) took up to 260,000 boxes. Here such a box is split in `z` while `4 h3 > h0`
(`z`'s half width above a quarter of the radial one). Box test and recursion are those of program 5 (`P5.chkV`). -/
set_option autoImplicit false
namespace SigmaFifteen.FarR.Pair
open SigmaFifteen.FarR.OneB (I64)
open SigmaFifteen.FarR.OneB.I64
open TM
namespace Z
/-- split a polar box of `x - w` in `z` while `4 h3 > h0`, else follow `k` -/
def yzSplit (b : Bv) (k : Nat × (I64 BB × I64 BB)) : Nat × (I64 BB × I64 BB) :=
  match b.k with
  | .yp .. => if b.h0 < 4 * b.h3 then (3, k.2) else k
  | _ => k
section
variable (Pf : Array Act → Pos → TM → Prop) (H : ∀ A, Rules A (Pf A)) (h0 : ∀ A, Pf A p0 (TM.cst TM.zz))
/-- **program 6** with the heuristic of program 3 -/
def chkY6 (bp0 bp1 : Pp.BP) (z0 z1 : Int) (single : Bool) (tol : Float) (n d : Nat) (b : Bv) : Bool :=
  P5.chkV Pf H h0 bp0 bp1 z0 z1 single tol (fun b => (yzSplit b (spY3 bp0 bp1 z0 z1 single tol b)).1) (fun b => (yzSplit b (spY3 bp0 bp1 z0 z1 single tol b)).2) n (t5Of b) d 0 b
/-- **program 6** with the heuristic of program 4 -/
def chkY6x (bp0 bp1 : Pp.BP) (z0 z1 : Int) (single : Bool) (tol : Float) (n d : Nat) (b : Bv) : Bool :=
  P5.chkV Pf H h0 bp0 bp1 z0 z1 single tol (fun b => (yzSplit b (spY4 bp0 bp1 z0 z1 single tol b)).1) (fun b => (yzSplit b (spY4 bp0 bp1 z0 z1 single tol b)).2) n (t5Of b) d 0 b
end
end Z
end SigmaFifteen.FarR.Pair
