import Solutions.Sigma15R.PrVp
import Solutions.Sigma15R.PpC
/-! # Pairs: the run of one z cell (program, no Mathlib)

Base cells (roots): slice `J = 256 k` (`k < 44`, psi/pi in [k/256 - 1/512, k/256 + 1/512]), row `i2 < 256` (x2 in [i2/256, (i2+1)/256]),
column `i1 < 256` (x1 in [i1/128, (i1+1)/128]), z in the whole z cell; together they cover [0,2] x [0,1] x [0, pi/6] (hs = 7).
The split heuristic (floating point) only steers the recursion; soundness does not depend on it. -/
set_option autoImplicit false
namespace SigmaFifteen.FarR.Pair
open SigmaFifteen.FarR.OneB (I64)
open SigmaFifteen.FarR.OneB.I64
open TM
namespace Z
def dl (p1 p2 : Float) : Float := Id.run do
  let j0 := p2.round; let mut b := 1e9
  for dj in [0:3] do
    let j := j0 + dj.toFloat - 1
    let i0 := ((p1 - j) / 2).round
    for di in [0:3] do
      let i := i0 + di.toFloat - 1
      let d := (p1 - 2*i - j)^2 + 3*(p2 - j)^2
      if d < b then b := d
  return b.sqrt
def sc : Float := 2.3283064365386963e-10
def spF (zwt pw : Float) (single : Bool) (b : Bx) : Nat := Id.run do
  let x1 := Float.ofInt b.x1 * sc; let x2 := Float.ofInt b.x2 * sc; let v := Float.ofInt b.v * sc * 3.141592653589793; let z := Float.ofInt b.z * sc
  let s0 := Float.ofInt b.h1 * sc; let s1 := Float.ofInt b.h2 * sc * 1.7320508075688772; let s2 := Float.ofInt b.hv * sc * 3.141592653589793 * z; let s3 := Float.ofInt b.hz * sc
  let e := s0 + s1 + s2 + s3
  let w1 := z * v.cos; let w2 := z * v.sin / 1.7320508075688772
  let f := fun d : Float => (1 / (if d < 0.5 * e then 0.5 * e else d)) ^ pw
  let rx := f (dl x1 x2); let rw := f (dl w1 w2); let ry := if single then 0 else f (dl (x1 - w1) (x2 - w2))
  let a := #[s0 * (rx + ry), s1 * (rx + ry), s2 * (rw + ry), s3 * (rw + ry) * zwt]
  let mut k := 0
  for i in [1:4] do
    if a[i]! > a[k]! then k := i
  return k
def nearL (p1 p2 : Float) : Float × Float := Id.run do
  let j0 := p2.round; let mut b := 1e9; let mut best := (0.0, 0.0)
  for dj in [0:3] do
    let j := j0 + dj.toFloat - 1
    let i0 := ((p1 - j) / 2).round
    for di in [0:3] do
      let i := i0 + di.toFloat - 1
      let d := (p1 - 2*i - j)^2 + 3*(p2 - j)^2
      if d < b then b := d; best := (2*i + j, j)
  return best
def spV (zwt pw cf : Float) (single : Bool) (b : Bv) (aw fl : Float) : Nat × (SigmaFifteen.FarR.OneB.I64 SigmaFifteen.FarR.Pair.BB × SigmaFifteen.FarR.OneB.I64 SigmaFifteen.FarR.Pair.BB) :=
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
    if dw < cf * ew then (6, let l := nearL w1 w2; (toI l.1, toI l.2))
    else if dx < cf * ex then (4, let l := nearL x1 x2; (toI l.1, toI l.2))
    else if !single && dy < cf * e && ew > ex then (if Float.ofInt b.h2 * 3.141592653589793 * z > Float.ofInt b.h3 then 2 else 3, default)
    else if !single && dy < cf * e then (5, let l := nearL (x1 - w1) (x2 - w2); (toI l.1, toI l.2))
    else (spF zwt pw single bx, default)
  | .wp .. =>
    let a := #[Float.ofInt b.h0 * sc, Float.ofInt b.h1 * sc * 1.7320508075688772, Float.ofInt b.h2 * sc * 3.141592653589793 * (max (Float.ofInt (b.c3 + b.h3) * sc) 0.05), Float.ofInt b.h3 * sc]
    Id.run do
      let mut k := 0
      for i in [1:4] do
        if a[i]! > a[k]! then k := i
      return (k, default)
  | _ =>
    let z := Float.ofInt b.c3 * sc
    let a := #[Float.ofInt b.h0 * sc, Float.ofInt b.h1 * sc * 3.141592653589793 * (max (Float.ofInt (b.c0 + b.h0) * sc) fl) * aw, Float.ofInt b.h2 * sc * 3.141592653589793 * z, Float.ofInt b.h3 * sc]
    Id.run do
      let mut k := 0
      for i in [1:4] do
        if a[i]! > a[k]! then k := i
      return (k, default)
def gapB (bp0 bp1 : Pp.BP) (z0 z1 : Int) (single : Bool) (tol : Float) (b : Bv) : Float :=
  let f := b.fm z0 z1
  if b.out f || outDom f z0 z1 then 1e9 else
  match Pp.tpTM bp0 f.X1 f.X2 f.Ps, Pp.tpTM bp1 f.X1 f.X2 f.Ps with
  | some T0, some T1 =>
    let L := T0.add (f.S.mul (T1.sub T0))
    match cellQ (fun _ _ _ => True) rulesT (fun _ => trivial) f.X1 f.X2 f.W1 f.W2 f.Z f.sX f.sW f.sY single tol with
    | some cc => if cc.R.ok && L.ok then gapK L cc.R else -1e9
    | none => -1e9
  | _, _ => -1e9
def probe (bp0 bp1 : Pp.BP) (z0 z1 : Int) (single : Bool) (tol : Float) (b : Bv) (kh : Nat) : Nat :=
  if kh == 3 then 3 else
  let g := fun k => let p := b.halves k; min (gapB bp0 bp1 z0 z1 single tol p.1) (gapB bp0 bp1 z0 z1 single tol p.2)
  let gp := gapB bp0 bp1 z0 z1 single tol b
  let gz := g 3; let gk := g kh
  if gp > -1e8 && gz > -1e8 && gz - gp > 0.02 && gz - gp > 2 * (gk - gp) then 3 else kh

/-- the spread of the interpolation in z over the box, units of H (TP) -/
def zspread (bp0 bp1 : Pp.BP) (z0 z1 : Int) (b : Bv) : Float :=
  let f := b.fm z0 z1
  match Pp.tpTM bp0 f.X1 f.X2 f.Ps, Pp.tpTM bp1 f.X1 f.X2 f.Ps with
  | some T0, some T1 => (Float.ofInt (T1.c.z - T0.c.z)).abs * 32 / 67108864 * Float.ofInt (2 * b.h3) / Float.ofInt (16 * (z1 - z0))
  | _, _ => 0

/-- the weights of the angle in a polar box of `x` or `x - w`: where the P side is defined, the angle counts 3 times its length at radius
`max ρ .01`; where it is not (the box sticks out of the base cell), its true length -/
def awZ (bp0 : Pp.BP) (z0 z1 : Int) (b : Bv) : Float × Float :=
  match b.k with
  | .xp .. | .yp .. => let f := b.fm z0 z1; if (Pp.tpTM bp0 f.X1 f.X2 f.Ps).isSome then (3, 0.01) else (1, 0)
  | _ => (1, 0.01)
/-- the heuristic: split direction or cover kind, and the lattice point of a cover; the split in z is probed for |z - 2| < .003 and where the interpolation in z spreads by more than .15 -/
def spZ (bp0 bp1 : Pp.BP) (z0 z1 : Int) (single : Bool) (tol : Float) (b : Bv) : Nat × (I64 BB × I64 BB) :=
  let (aw, fl) := awZ bp0 z0 z1 b
  let (k, l) := spV 1.0 0.5 2.0 single b aw fl
  ((if k < 4 && (match b.k with | .cart => true | _ => false) && ((b.c3 - 8589934592).natAbs < 12884902 || zspread bp0 bp1 z0 z1 b > 0.15) then probe bp0 bp1 z0 z1 single tol b k else k), l)

/-- the root box of a base cell (hs = 7) and a z cell `[z0, z1] / 2^28` -/
def rootB (z0 z1 : Int) (k : Nat) (i2 i1 : Int) : Bv :=
  ⟨.cart, (2 * i1 + 1) * 2 ^ 24, 2 ^ 24, (2 * i2 + 1) * 2 ^ 23, 2 ^ 23, (k : Int) * 2 ^ 24, 2 ^ 23, 8 * (z0 + z1), 8 * (z1 - z0)⟩

section
variable (Pf : Array Act → Pos → TM → Prop) (H : ∀ A, Rules A (Pf A)) (h0 : ∀ A, Pf A p0 (TM.cst TM.zz))
/-- one base cell -/
def rootOK (nd0 nd1 : Pp.ND) (z0 z1 : Int) (single : Bool) (tol : Float) (n d : Nat) (k : Nat) (i2 i1 : Int) : Bool :=
  match Pp.slice nd0 (256 * k), Pp.slice nd1 (256 * k) with
  | some s0, some s1 => match Pp.row s0 i2, Pp.row s1 i2 with
    | some r0, some r1 => match Pp.base r0 i1, Pp.base r1 i1 with
      | some bp0, some bp1 =>
        chkV Pf H h0 bp0 bp1 z0 z1 single tol (fun b => (spZ bp0 bp1 z0 z1 single tol b).1) (fun b => (spZ bp0 bp1 z0 z1 single tol b).2) n d (rootB z0 z1 k i2 i1)
      | _, _ => false
    | _, _ => false
  | _, _ => false

/-- all base cells of the slices `k0 ≤ k < k1` (the slices, rows are computed once) -/
def blockOK (nd0 nd1 : Pp.ND) (z0 z1 : Int) (single : Bool) (tol : Float) (n d : Nat) (k0 k1 : Nat) : Bool :=
  (List.range (k1 - k0)).all fun j =>
    let k := k0 + j
    match Pp.slice nd0 (256 * k), Pp.slice nd1 (256 * k) with
    | some s0, some s1 => (List.range 256).all fun i2' =>
        let i2 : Int := i2'
        match Pp.row s0 i2, Pp.row s1 i2 with
        | some r0, some r1 => (List.range 256).all fun i1' =>
            let i1 : Int := i1'
            match Pp.base r0 i1, Pp.base r1 i1 with
            | some bp0, some bp1 =>
              chkV Pf H h0 bp0 bp1 z0 z1 single tol (fun b => (spZ bp0 bp1 z0 z1 single tol b).1) (fun b => (spZ bp0 bp1 z0 z1 single tol b).2) n d (rootB z0 z1 k i2 i1)
            | _, _ => false
        | _, _ => false
    | _, _ => false
end
end Z
end SigmaFifteen.FarR.Pair
