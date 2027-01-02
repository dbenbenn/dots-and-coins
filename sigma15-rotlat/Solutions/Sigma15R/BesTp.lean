import Solutions.Sigma15R.BesSp
/-! # Pairs: the run of a z cell with any checker of a box (program, no Mathlib)

The same loops as `BesQp`; the checker is an argument `ck`. Soundness (`BesT`) holds for every checker with the statement of `chkV_sound`. -/
set_option autoImplicit false
namespace SigmaFifteen.Bes.Q
open SigmaFifteen.FarR SigmaFifteen.FarR.Pair SigmaFifteen.FarR.Pair.Z
open SigmaFifteen.FarR.OneB (I64)

/-- a checker of a box with its recursion: `bp0 bp1 z0 z1 single tol n d b` -/
abbrev Chk := (Pf : Array Act → Pos → TM → Prop) → (∀ A, Rules A (Pf A)) → (∀ A, Pf A p0 (TM.cst TM.zz)) → Pp.BP → Pp.BP → Int → Int → Bool → Float → Nat → Nat → Bv → Bool
/-- the test of one box, without recursion -/
abbrev Bxt := (Pf : Array Act → Pos → TM → Prop) → (∀ A, Rules A (Pf A)) → (∀ A, Pf A p0 (TM.cst TM.zz)) → Pp.BP → Pp.BP → Int → Int → Bool → Float → Bv → Bool
section
variable (Pf : Array Act → Pos → TM → Prop) (H : ∀ A, Rules A (Pf A)) (h0 : ∀ A, Pf A p0 (TM.cst TM.zz))
/-- number of failed base cells in the rows `r, …, r + m - 1` of slice `k` -/
def rowsBadC (ck : Chk) (nd0 nd1 : Pp.ND) (z0 z1 : Int) (single : Bool) (tol : Float) (n d k r m : Nat) : Nat :=
  rowsG (Pp.slice nd0 (256 * k)) (Pp.slice nd1 (256 * k)) Pp.row Pp.base
    (fun bp0 bp1 r i => ck Pf H h0 bp0 bp1 z0 z1 single tol n d (rootB z0 z1 k (Int.ofNat r) (Int.ofNat i)))
    (bad k) r m
/-- the sum over a list of tasks `(k, r, m)`, computed in parallel -/
def tasksBadC (ck : Chk) (nd0 nd1 : Pp.ND) (z0 z1 : Int) (single : Bool) (tol : Float) (n d : Nat) (l : List (Nat × Nat × Nat)) : Nat :=
  (l.map fun t => Task.spawn fun _ => rowsBadC Pf H h0 ck nd0 nd1 z0 z1 single tol n d t.1 t.2.1 t.2.2).foldl (fun c t => c + t.get) 0
end

/-! ### Diagnosis, as in `BesQp` -/
partial def findBadC (bx : Bxt) (sp : Heur) (bp0 bp1 : Pp.BP) (z0 z1 : Int) (single : Bool) (tol : Float) (n : Nat) (cap : Nat) (d : Nat) (b : Bv) (c : Nat) : Option Bv × Nat :=
  if c ≥ cap then (some b, c) else
  if bx (fun _ _ _ => True) rulesT (fun _ => trivial) bp0 bp1 z0 z1 single tol b then (none, c + 1) else
  if d = 0 then (some b, c + 1) else
  let s := sp bp0 bp1 z0 z1 single tol b
  let L := if s.1 < 4 then (let p := b.halves s.1; some [p.1, p.2]) else if s.1 == 6 then coverW z0 z1 b s.2.1 s.2.2 n else cover z0 z1 b (s.1 == 5) s.2.1 s.2.2 n
  match L with
  | none => (some b, c + 1)
  | some L => Id.run do
    let mut c := c + 1
    for p in L do
      let r := findBadC bx sp bp0 bp1 z0 z1 single tol n cap (d - 1) p c
      c := r.2
      if r.1.isSome then return (r.1, c)
    return (none, c)
def reportC (bx : Bxt) (sp : Heur) (nd0 nd1 : Pp.ND) (z0 z1 : Int) (single : Bool) (tol : Float) (n d cap k r i : Nat) : String :=
  match Pp.slice nd0 (256 * k), Pp.slice nd1 (256 * k) with
  | some s0, some s1 => match Pp.row s0 (Int.ofNat r), Pp.row s1 (Int.ofNat r) with
    | some r0, some r1 => match Pp.base r0 (Int.ofNat i), Pp.base r1 (Int.ofNat i) with
      | some b0, some b1 =>
        let B := rootB z0 z1 k (Int.ofNat r) (Int.ofNat i)
        let F := fun (x : Int) => (Float.ofInt x) / 4294967296
        match findBadC bx sp b0 b1 z0 z1 single tol n cap d B 0 with
        | (none, c) => s!"ROOT {k} {r} {i} passes, {c} boxes"
        | (some b, c) => s!"ROOT {k} {r} {i} x ({F B.c0}, {F B.c1}) psi/pi {F B.c2}: refused {kdS b.k} center {F b.c0} {F b.c1} {F b.c2} {F b.c3} half widths {F b.h0} {F b.h1} {F b.h2} {F b.h3} gap {gapB b0 b1 z0 z1 single tol b} root gap {gapB b0 b1 z0 z1 single tol B} boxes {c}"
      | _, _ => s!"ROOT {k} {r} {i}: base refused"
    | _, _ => s!"ROOT {k} {r} {i}: row refused"
  | _, _ => s!"ROOT {k} {r} {i}: slice refused"
def probeRowC (bx : Bxt) (sp : Heur) (nd0 nd1 : Pp.ND) (z0 z1 : Int) (single : Bool) (tol : Float) (n d cap big k r : Nat) : Nat × List (Nat × Nat × Bool) :=
  match Pp.slice nd0 (256 * k), Pp.slice nd1 (256 * k) with
  | some s0, some s1 => match Pp.row s0 (Int.ofNat r), Pp.row s1 (Int.ofNat r) with
    | some r0, some r1 => (List.range 256).foldl (fun s i => match Pp.base r0 (Int.ofNat i), Pp.base r1 (Int.ofNat i) with
      | some b0, some b1 => let f := findBadC bx sp b0 b1 z0 z1 single tol n cap d (rootB z0 z1 k (Int.ofNat r) (Int.ofNat i)) 0
        (s.1 + f.2, if f.1.isSome || f.2 ≥ big then (i, f.2, f.1.isSome) :: s.2 else s.2)
      | _, _ => (s.1, (i, 0, true) :: s.2)) (0, [])
    | _, _ => (0, [(999, 0, true)])
  | _, _ => (0, [(999, 0, true)])
def probeC (bx : Bxt) (sp : Heur) (nd0 nd1 : Pp.ND) (z0 z1 : Int) (single : Bool) (tol : Float) (n d cap big : Nat) (l : List (Nat × Nat)) : List ((Nat × Nat) × Nat × List (Nat × Nat × Bool)) :=
  (l.map fun t => (t, Task.spawn fun _ => probeRowC bx sp nd0 nd1 z0 z1 single tol n d cap big t.1 t.2)).map fun p => (p.1, p.2.get)
def reportsC (bx : Bxt) (sp : Heur) (nd0 nd1 : Pp.ND) (z0 z1 : Int) (single : Bool) (tol : Float) (n d cap : Nat) (l : List (Nat × Nat × Nat)) : List String :=
  (l.map fun t => Task.spawn fun _ => reportC bx sp nd0 nd1 z0 z1 single tol n d cap t.1 t.2.1 t.2.2).map Task.get
end SigmaFifteen.Bes.Q
