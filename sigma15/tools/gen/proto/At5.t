import Solutions.Sigma15.SxF3
import Solutions.Sigma15.Ex.QRule
import Sf
open SigmaFifteen SigmaFifteen.Num SigmaFifteen.Sx SigmaFifteen.Pr
def nums (s : String) : Array Nat := ((s.splitOn " ").filterMap String.toNat?).toArray
def rdB (f : String) : IO (Array Bb) := do
  let L ← IO.FS.lines f
  let bx (a : Array Nat) (o : Nat) : Box := ⟨a[o]!, a[o+1]!, a[o+2]!, a[o+3]!, a[o+4]!, a[o+5]!, a[o+6]!, a[o+7]!, a[o+8]!, a[o+9]!⟩
  return (L.extract 2 L.size).map fun s =>
    let a := nums s
    (⟨(a[0]!, a[1]!), (List.range ((a.size - 4) / 21)).map fun i => ⟨bx a (4 + 21*i), bx a (14 + 21*i), a[24 + 21*i]!⟩, a[2]!, a[3]!⟩ : Bb)
abbrev St := Array Float
partial def walk (K : Ctx) (tol : Float) (dm : Nat) (Z : Array Nat) (dp w : Nat) (B : Bx) (S : IO.Ref St) : IO Unit := do
  let t0 ← IO.monoNanosNow
  let bd := Bd.of B K.C
  let R := recs K.tab K.tb K.cd bd (Sx.TU / 64)
  let wr := wraps (SigmaFifteen.Sf.nbK K) R
  let ks := R.foldl (fun s r => s.modify r.kind (· + 1)) (Array.replicate 10 (0:Nat))
  if ks.getD 1 (0:Nat) > 1000 then IO.println "?"
  let t1 ← IO.monoNanosNow
  let co := (R.foldl (fun s r => s + SigmaFifteen.Sf.costR K.T.toFloat r) 0) + (if wr then K.n.toFloat else 0)
  let ax := B.X.b.x.toInt.natAbs + B.Y.b.x.toInt.natAbs; let ay := B.X.c.x.toInt.natAbs + B.Y.c.x.toInt.natAbs
  let add := fun (i : Nat) (x : Float) => S.modify fun s => s.modify i (· + x)
  add 0 ((t1 - t0).toFloat); add 1 1
  if (ks.getD 3 (0:Nat)) > 0 then do add 2 1; add 3 (t1 - t0).toFloat
  if wr then add 4 1
  if (ks.getD 2 (0:Nat)) > 0 then add 5 1
  let split := dp < dm ∧ 0 < ax + ay ∧ co * w.toFloat / (65536.0 * 256) > tol
  if split then
    let d := if ax = 0 then true else if ay = 0 then false else SigmaFifteen.Sf.dirS K bd.f R
    match SigmaFifteen.Sf.half d (-1) B, SigmaFifteen.Sf.half d 1 B with
    | some B0, some B1 =>
      let t2 ← IO.monoNanosNow
      add 6 (t2 - t1).toFloat
      walk K tol dm Z (dp+1) (w/2) B0 S; walk K tol dm Z (dp+1) (w/2) B1 S
    | _, _ => add 7 1
  else
    add (10 + dp) 1; add (20 + dp) (co * w.toFloat / (65536.0 * 256))
    if ax + ay = 0 then add 8 1; add 9 (co * w.toFloat / (65536.0 * 256))
    let q := if wr then (halfs K.n K.T w false K.n 0 Z, true) else region K.n K.T w false (SigmaFifteen.Sf.nbK K) R Z
    if q.1.size = 5 then IO.println "!"
    let t2 ← IO.monoNanosNow
    add 30 (t2 - t1).toFloat
def job (s : String) : IO Unit := do
  let w := (s.splitOn " ").toArray
  let b ← rdB w[0]!; let n := w[1]!.toNat!; let tol := w[4]!.toNat!.toFloat / 1000; let dm := w[5]!.toNat!
  let tb := Tb.of tabV; let C := mkCell w[2]!.toNat! w[3]!.toNat!; let T := Sx.TU / n
  match Cd.of C with
  | none => IO.println "no cell"
  | some cd =>
    let K : Ctx := ⟨tabV, tb, C, cd, n, T⟩
    let S ← IO.mkRef (Array.replicate 32 (0:Float))
    let Z := Array.replicate (12 * n + 2) 0; let mut o := ""; let mut pp := 0
    for (x, i) in b.toList.zipIdx do if i % 16 == 3 then for P in x.P do
      pp := pp + 1
      match Bx.of P.b with
      | none => pure ()
      | some X => walk K tol dm Z 0 (P.w * 256) X S
    let s ← S.get; let g := fun i => (s.getD i 0)
    IO.println s!"{w[0]!.drop 27} n {n} r {C.rl.toFloat / 2^28} disks {cd.ds.size} tol {tol}: pieces {pp}, boxes {g 1}, records {g 0/1e9} s; crude boxes {g 2} in {g 3/1e9} s; wrap {g 4}; tangent {g 5}; halving {g 6/1e9} s fail {g 7}; deposits {g 30/1e9} s; blobs {g 8} cost {g 9}; leaves {(List.range 10).map fun i => g (10+i)}; cost {(List.range 10).map fun i => g (20+i)}"
def mainE : IO Unit := do
  for s in (← IO.FS.lines (← IO.getEnv "JOBS").get!) do job s
#eval mainE
