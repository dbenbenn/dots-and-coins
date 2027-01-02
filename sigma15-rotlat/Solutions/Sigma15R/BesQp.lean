import Solutions.Sigma15R.PrZp
import Solutions.Sigma15R.PrWp
import Solutions.Sigma15R.BesC
/-! # Pairs: parts of the run of a z cell, and the waves of a node as orbit representatives (program, no Mathlib) -/
set_option autoImplicit false
namespace SigmaFifteen.Bes.Q
open SigmaFifteen.FarR SigmaFifteen.FarR.Pair SigmaFifteen.FarR.Pair.Z

/-! ### Waves. Nothing here is trusted: `symOK`, `prep` and `wdsOK` check the list that comes out. -/
/-- the images of a frequency under the group of order 12, each once; the sign is that of `D` -/
def orb (a b : Int) : List (Int × Int × Bool) :=
  let r := (List.range 5).foldl (fun (l : List (Int × Int)) _ => match l with | p :: _ => ((p.1 - p.2) / 2, (3 * p.1 + p.2) / 2) :: l | [] => []) [(a, b)]
  (r.map (fun p => (p.1, p.2, true)) ++ r.map (fun p => (-p.1, p.2, false))).foldl (fun l p => if l.any fun q => q.1 == p.1 && q.2.1 == p.2.1 then l else p :: l) []
/-- block `i` of the data: `a, b`, then `C, D` for the modes `0 … M` -/
def blkW (M : Nat) (v : Array Int) (i : Nat) (l : List WD) : List WD :=
  let o := i * (2 * M + 4)
  (orb v[o]! v[o + 1]!).foldl (fun l p => (List.range (M + 1)).foldr (fun m l => ⟨p.1, p.2.1, m, v[o + 2 + 2 * m]!, if p.2.2 then v[o + 3 + 2 * m]! else -v[o + 3 + 2 * m]!⟩ :: l) l) l
/-- all waves from the representatives of the orbits -/
def expand (M : Nat) (s : String) : List WD :=
  let v := decS s
  (List.range (v.size / (2 * M + 4))).foldr (fun i l => blkW M v i l) []
/-- the prepared data of a node (empty if a test fails) -/
def mkND (P0 : Int) (l : List WD) : Pp.ND := match Pp.prep 7 P0 l with | some n => n | none => ⟨0, 0, 0, #[]⟩

/-! ### Rows of base cells -/
/-- a failed base cell is reported on stderr -/
def bad (k r i : Nat) : Bool := dbgTrace s!"BAD {k} {r} {i}" fun _ => false
section
variable {S R B : Type}
/-- the loops over arbitrary functions, so that the proof never unfolds the program -/
@[specialize] def colG (bs : R → Int → Option B) (ck : B → B → Nat → Bool) (bd : Nat → Bool) (r0 r1 : R) (c i : Nat) : Nat :=
  match bs r0 (Int.ofNat i), bs r1 (Int.ofNat i) with
  | some b0, some b1 => if ck b0 b1 i || bd i then c else c + 1
  | _, _ => c + 1
@[specialize] def rowG (rw : S → Int → Option R) (bs : R → Int → Option B) (ck : B → B → Nat → Nat → Bool) (bd : Nat → Nat → Bool) (s0 s1 : S) (c r : Nat) : Nat :=
  match rw s0 (Int.ofNat r), rw s1 (Int.ofNat r) with
  | some r0, some r1 => (List.range 256).foldl (colG bs (fun a b => ck a b r) (bd r) r0 r1) c
  | _, _ => c + 1
@[specialize] def rowsG (sl0 sl1 : Option S) (rw : S → Int → Option R) (bs : R → Int → Option B) (ck : B → B → Nat → Nat → Bool) (bd : Nat → Nat → Bool) (r m : Nat) : Nat :=
  match sl0, sl1 with
  | some s0, some s1 => (List.range m).foldl (fun c j => rowG rw bs ck bd s0 s1 c (r + j)) 0
  | _, _ => 1
end
section
variable (Pf : Array Act → Pos → TM → Prop) (H : ∀ A, Rules A (Pf A)) (h0 : ∀ A, Pf A p0 (TM.cst TM.zz))
/-- number of failed base cells in the rows `r, …, r + m - 1` of slice `k` -/
def rowsBad (nd0 nd1 : Pp.ND) (z0 z1 : Int) (single : Bool) (tol : Float) (n d k r m : Nat) : Nat :=
  rowsG (Pp.slice nd0 (256 * k)) (Pp.slice nd1 (256 * k)) Pp.row Pp.base
    (fun bp0 bp1 r i => chkV Pf H h0 bp0 bp1 z0 z1 single tol (fun b => (spZ bp0 bp1 z0 z1 single tol b).1) (fun b => (spZ bp0 bp1 z0 z1 single tol b).2) n d (rootB z0 z1 k (Int.ofNat r) (Int.ofNat i)))
    (bad k) r m
/-- the sum over a list of tasks `(k, r, m)`, computed in parallel -/
def tasksBad (nd0 nd1 : Pp.ND) (z0 z1 : Int) (single : Bool) (tol : Float) (n d : Nat) (l : List (Nat × Nat × Nat)) : Nat :=
  (l.map fun t => Task.spawn fun _ => rowsBad Pf H h0 nd0 nd1 z0 z1 single tol n d t.1 t.2.1 t.2.2).foldl (fun c t => c + t.get) 0
end
/-- the tasks of the slices `k0 ≤ k < k1`, `w` rows each -/
def tasksOf (k0 k1 w : Nat) : List (Nat × Nat × Nat) := (List.range (k1 - k0)).flatMap fun j => (List.range (256 / w)).map fun i => (k0 + j, i * w, w)

/-! ### Where a base cell fails (diagnosis, nothing is proved about it) -/
/-- the first box that is refused at the end of the recursion, and the number of boxes looked at (at most `cap`) -/
partial def findBad (bp0 bp1 : Pp.BP) (z0 z1 : Int) (single : Bool) (tol : Float) (n : Nat) (cap : Nat) (d : Nat) (b : Bv) (c : Nat) : Option Bv × Nat :=
  if c ≥ cap then (some b, c) else
  if boxV (fun _ _ _ => True) rulesT (fun _ => trivial) bp0 bp1 z0 z1 single tol b then (none, c + 1) else
  if d = 0 then (some b, c + 1) else
  let s := spZ bp0 bp1 z0 z1 single tol b
  let L := if s.1 < 4 then (let p := b.halves s.1; some [p.1, p.2]) else if s.1 == 6 then coverW z0 z1 b s.2.1 s.2.2 n else cover z0 z1 b (s.1 == 5) s.2.1 s.2.2 n
  match L with
  | none => (some b, c + 1)
  | some L => Id.run do
    let mut c := c + 1
    for p in L do
      let r := findBad bp0 bp1 z0 z1 single tol n cap (d - 1) p c
      c := r.2
      if r.1.isSome then return (r.1, c)
    return (none, c)
def kdS : Kd → String | .cart => "cart" | .xp .. => "x-polar" | .yp .. => "(x-w)-polar" | .wp .. => "w-polar"
/-- one line about the base cell `(k, r, i)` -/
def report (nd0 nd1 : Pp.ND) (z0 z1 : Int) (single : Bool) (tol : Float) (n d cap k r i : Nat) : String :=
  match Pp.slice nd0 (256 * k), Pp.slice nd1 (256 * k) with
  | some s0, some s1 => match Pp.row s0 (Int.ofNat r), Pp.row s1 (Int.ofNat r) with
    | some r0, some r1 => match Pp.base r0 (Int.ofNat i), Pp.base r1 (Int.ofNat i) with
      | some b0, some b1 =>
        let B := rootB z0 z1 k (Int.ofNat r) (Int.ofNat i)
        let F := fun (x : Int) => (Float.ofInt x) / 4294967296
        match findBad b0 b1 z0 z1 single tol n cap d B 0 with
        | (none, c) => s!"ROOT {k} {r} {i} passes, {c} boxes"
        | (some b, c) => s!"ROOT {k} {r} {i} x ({F B.c0}, {F B.c1}) psi/pi {F B.c2}: refused {kdS b.k} center {F b.c0} {F b.c1} {F b.c2} {F b.c3} half widths {F b.h0} {F b.h1} {F b.h2} {F b.h3} gap {gapB b0 b1 z0 z1 single tol b} root gap {gapB b0 b1 z0 z1 single tol B} boxes {c}"
      | _, _ => s!"ROOT {k} {r} {i}: base refused"
    | _, _ => s!"ROOT {k} {r} {i}: row refused"
  | _, _ => s!"ROOT {k} {r} {i}: slice refused"
/-- a row with a cap for each base cell: number of boxes, and the base cells `(i, boxes, failed)` that failed or needed at least `big` boxes -/
def probeRow (nd0 nd1 : Pp.ND) (z0 z1 : Int) (single : Bool) (tol : Float) (n d cap big k r : Nat) : Nat × List (Nat × Nat × Bool) :=
  match Pp.slice nd0 (256 * k), Pp.slice nd1 (256 * k) with
  | some s0, some s1 => match Pp.row s0 (Int.ofNat r), Pp.row s1 (Int.ofNat r) with
    | some r0, some r1 => (List.range 256).foldl (fun s i => match Pp.base r0 (Int.ofNat i), Pp.base r1 (Int.ofNat i) with
      | some b0, some b1 => let f := findBad b0 b1 z0 z1 single tol n cap d (rootB z0 z1 k (Int.ofNat r) (Int.ofNat i)) 0
        (s.1 + f.2, if f.1.isSome || f.2 ≥ big then (i, f.2, f.1.isSome) :: s.2 else s.2)
      | _, _ => (s.1, (i, 0, true) :: s.2)) (0, [])
    | _, _ => (0, [(999, 0, true)])
  | _, _ => (0, [(999, 0, true)])
/-- the rows in parallel -/
def probe (nd0 nd1 : Pp.ND) (z0 z1 : Int) (single : Bool) (tol : Float) (n d cap big : Nat) (l : List (Nat × Nat)) : List ((Nat × Nat) × Nat × List (Nat × Nat × Bool)) :=
  (l.map fun t => (t, Task.spawn fun _ => probeRow nd0 nd1 z0 z1 single tol n d cap big t.1 t.2)).map fun p => (p.1, p.2.get)
def reports (nd0 nd1 : Pp.ND) (z0 z1 : Int) (single : Bool) (tol : Float) (n d cap : Nat) (l : List (Nat × Nat × Nat)) : List String :=
  (l.map fun t => Task.spawn fun _ => report nd0 nd1 z0 z1 single tol n d cap t.1 t.2.1 t.2.2).map Task.get
end SigmaFifteen.Bes.Q
