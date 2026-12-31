import Solutions.Sigma15.SxF3
import Solutions.Sigma15.Ex.QRule
import Si
open SigmaFifteen SigmaFifteen.Num SigmaFifteen.Sx SigmaFifteen.Pr
def nums (s : String) : Array Nat := ((s.splitOn " ").filterMap String.toNat?).toArray
def rdB (f : String) : IO (Array Bb) := do
  let L ← IO.FS.lines f
  let bx (a : Array Nat) (o : Nat) : Box := ⟨a[o]!, a[o+1]!, a[o+2]!, a[o+3]!, a[o+4]!, a[o+5]!, a[o+6]!, a[o+7]!, a[o+8]!, a[o+9]!⟩
  return (L.extract 2 L.size).map fun s =>
    let a := nums s
    (⟨(a[0]!, a[1]!), (List.range ((a.size - 4) / 21)).map fun i => ⟨bx a (4 + 21*i), bx a (14 + 21*i), a[24 + 21*i]!⟩, a[2]!, a[3]!⟩ : Bb)
abbrev St := Array Float
def sumF (n f : Nat) (A : Array Nat) : Float := ((List.range n).foldl (fun s i => s + A.getD (12*i+f) 0) 0).toFloat
partial def walk (K : Ctx) (Z : Array Nat) (tol : Float) (dm : Nat) (dp w : Nat) (B : Bx) (S : IO.Ref St) (E : IO.Ref (Array String)) : IO Unit := do
  let bd := Bd.of B K.C
  let R := K.cd.ds.map fun D => SigmaFifteen.Si.rec1Q K.tab K.tb K.cd.C bd D (Sx.TU / 64)
  let wr := wraps (SigmaFifteen.Si.nbK K) R
  let (co, sx, sy) := SigmaFifteen.Si.estB K bd.f R
  let ax := B.X.b.x.toInt.natAbs + B.Y.b.x.toInt.natAbs; let ay := B.X.c.x.toInt.natAbs + B.Y.c.x.toInt.natAbs
  let add := fun (i : Nat) (x : Float) => S.modify fun s => s.modify i (· + x)
  if dp < dm ∧ 0 < ax + ay ∧ (co + (if wr then K.n.toFloat else 0)) * w.toFloat / (65536.0 * 1024) > tol then
    let d := if ax = 0 then true else if ay = 0 then false else decide (sx < sy)
    match SigmaFifteen.Si.half d (-1) B, SigmaFifteen.Si.half d 1 B with
    | some B0, some B1 => walk K Z tol dm (dp+1) (w/2) B0 S E; walk K Z tol dm (dp+1) (w/2) B1 S E
    | _, _ => add 7 1
  else
    let has := fun (k : Nat) => R.any fun r => r.kind == k
    let R := if has 9 then SigmaFifteen.Si.recs2 K.tab K.cd.C K.cd.ds bd R else R
    let wr := wraps (SigmaFifteen.Si.nbK K) R
    let A := if wr then (halfs K.n K.T w true K.n 0 Z) else (SigmaFifteen.Si.region K.n K.T w true (SigmaFifteen.Si.nbK K) R Z).1
    let c := (if ax + ay = 0 then 0 else if wr then 1 else if has 3 then 2 else if has 2 then 3 else 4) + (if dp = dm then 5 else 0)
    add (3 * c) (sumF K.n 8 A / K.T.toFloat / (65536.0 * 1024 * 16)); add (3 * c + 1) (w.toFloat / (65536.0 * 1024)); add (3 * c + 2) 1
    if sumF K.n 8 A / K.T.toFloat / (65536.0 * 1024 * 16) > 1 && (← E.get).size < 30 then
      let f := bd.f
      E.modify (·.push s!"dp {dp} w {w.toFloat / 67108864} wr {wr} eY {B.b.eY} (1-|y|)/r {(f.q2.sqrt - 1) / f.r} dx {(f.x * f.xx + f.y * f.yx) / f.r} dy {(f.x * f.xy + f.y * f.yy) / f.r} full x {(f.xx*f.xx+f.yx*f.yx).sqrt/f.r} y {(f.xy*f.xy+f.yy*f.yy).sqrt/f.r} kinds {R.map (·.kind)} widths {R.map fun r => (((r.sh - r.sl) + (r.eh - r.el)).toFloat / 1099511627776.0, (r.eh - r.sl).toFloat/ 1099511627776.0)}")
def job (s : String) : IO Unit := do
  let w := (s.splitOn " ").toArray
  let b ← rdB w[0]!; let n := w[1]!.toNat!; let tol := w[4]!.toNat!.toFloat / 1000; let dm := w[5]!.toNat!
  let tb := Tb.of tabV; let C := mkCell w[2]!.toNat! w[3]!.toNat!; let T := Sx.TU / n
  match Cd.of C with
  | none => IO.println "no cell"
  | some cd =>
    let K : Ctx := ⟨tabV, tb, C, cd, n, T⟩
    let E ← IO.mkRef (#[] : Array String)
    let S ← IO.mkRef (Array.replicate 32 (0:Float))
    let Z := Array.replicate (12 * n + 2) 0; let mut o := ""; let mut pp := 0
    for (x, i) in b.toList.zipIdx do if x.k.1 == 0 ∧ i % 8 == 3 then for P in x.P do
      pp := pp + 1
      match Bx.of P.b with
      | none => pure ()
      | some X => walk K Z tol dm 0 (P.w * 1024) X S E
    let s ← S.get; let g := fun i => (s.getD i 0)
    IO.println s!"{w[0]!.drop 27} n {n} r {C.rl.toFloat / 2^28}: pieces {pp} (dl sum, weight, number): blob {g 0} {g 1} {g 2}, wrap {g 3} {g 4} {g 5}, crude {g 6} {g 7} {g 8}, tangent {g 9} {g 10} {g 11}, linear {g 12} {g 13} {g 14} | at greatest depth: wrap {g 18} {g 19} {g 20}, crude {g 21} {g 22} {g 23}, tangent {g 24} {g 25} {g 26}, linear {g 27} {g 28} {g 29}"
    for e in (← E.get) do IO.println e
def mainE : IO Unit := do
  for s in (← IO.FS.lines (← IO.getEnv "JOBS").get!) do job s
#eval mainE
