import Solutions.Sigma15.SxPReg
/-!
# Boxes and cells for `SxPReg.lean`
-/
set_option autoImplicit false
namespace SigmaFifteen.Sx
open I
@[inline] def fl {A : Nat} (z : I A) : Float := z.x.toFloat / S28
/-- a box with the floating point data for a cell -/
def Bd.of (B : Bx) (C : Num.Cell) : Bd :=
  let x := fl B.X.a; let y := fl B.Y.a
  ⟨B, ⟨x, fl B.X.b, fl B.X.c, y, fl B.Y.b, fl B.Y.c, nf (C.rl + C.rp) / 2 / S28, nf C.rho / S28, x * x + y * y⟩⟩
/-- the disks that matter for a cell: neither too far nor too near -/
def disks (C : Num.Cell) : List Nat := (List.range 16384).filter fun i => Num.annIn C i && !Num.annLo C i
def mkDi (L : List Nat) (idx : Nat) : Option Di :=
  match Dk.of idx with
  | some D =>
    let x : Int := 2 * ((idx % 128 : Nat) : Int) + (idx / 128 : Nat) - 192; let y : Int := ((idx / 128 : Nat) : Int) - 64
    some ⟨D, Float.ofInt x, Float.ofInt y * Float.sqrt 3, idx, L.idxOf (idx + 1), L.idxOf (idx + 128), L.idxOf (idx - 127)⟩
  | none => none
def Cd.of (C : Num.Cell) : Option Cd :=
  let L := disks C
  match Ce.of C, L.mapM (mkDi L) with
  | some c, some ds => some ⟨c, ds.toArray⟩
  | _, _ => none
/-- records of a region -/
def recs (tab : Nat) (tb : Tb) (cd : Cd) (bd : Bd) (Tq : Nat) : Array Rc := cd.ds.map fun D => rec1 tab tb cd.C bd D Tq
/-- digits `1/2`, up to `1/2`, for all tiles: true for every region -/
def halfs (n T w : Nat) (sg : Bool) : Nat → Nat → Array Nat → Array Nat
  | 0, _, A => A
  | fuel + 1, i, A => halfs n T w sg fuel (i + 1) (first n w sg i (T / 2) (T / 2) (T - T / 2) A)
/-- together the arcs `a`, `b` go around the circle: `pairU` refuses them -/
def wrap (a b : Rc) : Bool :=
  let t := fun (ua ub : Nat) => decide (a.sl + ua + TU ≤ b.eh + ub) || decide (b.sl + ub + TU ≤ a.eh + ua)
  if a.kind = 0 ∨ b.kind = 0 then false else
  if b.sl + b.eh + TU < a.sl + a.eh then t 0 TU else if a.sl + a.eh + TU < b.sl + b.eh then t TU 0 else t 0 0
/-- some two neighbors do; happens at small distances -/
def wraps (nb : Nat → Nat → Nat) (R : Array Rc) : Bool :=
  (R.any fun r => decide (TU / 2 ≤ r.eh - r.sl)) && (List.range R.size).any fun k => (List.range 3).any fun q =>
    decide (nb k q < R.size) && wrap R[k]! R[nb k q]!
/-- `region`, or `halfs` where it is refused for a pair around the circle; nothing is claimed about `wraps` -/
def regW (n T w : Nat) (sg : Bool) (nb : Nat → Nat → Nat) (R : Array Rc) (A : Array Nat) : Array Nat × Bool :=
  if wraps nb R = true then (halfs n T w sg n 0 A, true) else region n T w sg nb R A
/-- a region of the box `bd` and the cell `cd` -/
def reg (tab : Nat) (tb : Tb) (cd : Cd) (bd : Bd) (n T w : Nat) (sg : Bool) (Tq : Nat) (A : Array Nat) : Array Nat × Bool :=
  regW n T w sg (fun k q => match cd.ds[k]? with | some d => nbr d q | none => cd.ds.size) (recs tab tb cd bd Tq) A
end SigmaFifteen.Sx
