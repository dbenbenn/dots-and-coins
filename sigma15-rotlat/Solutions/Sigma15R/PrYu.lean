import Solutions.Sigma15R.PrYs
/-! # Pairs, program 5: both box tests (program, no proofs)

Programs 1 and 2 take the hint for the half angle of a cut from the center of `N`, programs 3 and 4 from its lower end; near `N = 4` each refuses
boxes that the other proves. Program 5 tries program 3's box test and, from the root on (from depth 10 for roots at `ψ = 0`, `t5Of`), also that of programs 1 and 2 with the finer planner
tolerance `0.002` (the finer tolerance is needed: root (34,13,248) of the merged J cell is refused by both hints at `tol = 0.01`).
`chkY5` has the heuristic `spY3` (as program 3), `chkY5x` has `spY4` (as program 4). -/
set_option autoImplicit false
namespace SigmaFifteen.FarR.Pair
open SigmaFifteen.FarR.OneB (I64)
open SigmaFifteen.FarR.OneB.I64
open TM
namespace P5
section
variable (Pf : Array Act → Pos → TM → Prop) (H : ∀ A, Rules A (Pf A)) (h0 : ∀ A, Pf A p0 (TM.cst TM.zz))
/-- **the test of one box**: program 3's, then (`both`) that of programs 1 and 2 with the planner tolerance `0.002` -/
def boxV (bp0 bp1 : Pp.BP) (z0 z1 : Int) (single : Bool) (tol : Float) (both : Bool) (b : Bv) : Bool :=
  P3.boxV Pf H h0 bp0 bp1 z0 z1 single tol b || (both && Pair.boxV Pf H h0 bp0 bp1 z0 z1 single k0p002 b)
/-- **the recursion**; `k`: the depth of the box, both tests from depth `t5` on -/
def chkV (bp0 bp1 : Pp.BP) (z0 z1 : Int) (single : Bool) (tol : Float) (sp : Bv → Nat) (tr : Bv → I64 BB × I64 BB) (n t5 : Nat) : Nat → Nat → Bv → Bool
  | 0, k, b => boxV Pf H h0 bp0 bp1 z0 z1 single tol (decide (t5 ≤ k)) b
  | d + 1, k, b => boxV Pf H h0 bp0 bp1 z0 z1 single tol (decide (t5 ≤ k)) b ||
      (let s := sp b
       if s < 4 then (let p := b.halves s; chkV bp0 bp1 z0 z1 single tol sp tr n t5 d (k + 1) p.1 && chkV bp0 bp1 z0 z1 single tol sp tr n t5 d (k + 1) p.2)
       else match (if s == 6 then coverW z0 z1 b (tr b).1 (tr b).2 n else cover z0 z1 b (s == 5) (tr b).1 (tr b).2 n) with
         | some L => L.all (chkV bp0 bp1 z0 z1 single tol sp tr n t5 d (k + 1))
         | none => false)
end
end P5
namespace Z
/-- the depth from which the second box test is tried: 10 for a root at `ψ = 0` (slice 0: there the second test costs more than it saves), else 0 -/
def t5Of (b : Bv) : Nat := if 0 < b.c2 - b.h2 then 0 else 10
section
variable (Pf : Array Act → Pos → TM → Prop) (H : ∀ A, Rules A (Pf A)) (h0 : ∀ A, Pf A p0 (TM.cst TM.zz))
/-- **program 5** with the heuristic of program 3 -/
def chkY5 (bp0 bp1 : Pp.BP) (z0 z1 : Int) (single : Bool) (tol : Float) (n d : Nat) (b : Bv) : Bool :=
  P5.chkV Pf H h0 bp0 bp1 z0 z1 single tol (fun b => (spY3 bp0 bp1 z0 z1 single tol b).1) (fun b => (spY3 bp0 bp1 z0 z1 single tol b).2) n (t5Of b) d 0 b
/-- **program 5** with the heuristic of program 4 -/
def chkY5x (bp0 bp1 : Pp.BP) (z0 z1 : Int) (single : Bool) (tol : Float) (n d : Nat) (b : Bv) : Bool :=
  P5.chkV Pf H h0 bp0 bp1 z0 z1 single tol (fun b => (spY4 bp0 bp1 z0 z1 single tol b).1) (fun b => (spY4 bp0 bp1 z0 z1 single tol b).2) n (t5Of b) d 0 b
end
end Z
end SigmaFifteen.FarR.Pair
