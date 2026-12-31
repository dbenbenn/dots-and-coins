import Solutions.Sigma15.SxF3
import Solutions.Sigma15.Ex.QRule
import Sy0
open SigmaFifteen SigmaFifteen.Num SigmaFifteen.Sx SigmaFifteen.Pr
def nums (s : String) : Array Nat := ((s.splitOn " ").filterMap String.toNat?).toArray
def rdB (f : String) : IO (Nat × Array Bb) := do
  let L ← IO.FS.lines f
  let bx (a : Array Nat) (o : Nat) : Box := ⟨a[o]!, a[o+1]!, a[o+2]!, a[o+3]!, a[o+4]!, a[o+5]!, a[o+6]!, a[o+7]!, a[o+8]!, a[o+9]!⟩
  return ((nums L[0]!)[1]!, (L.extract 2 L.size).map fun s =>
    let a := nums s
    (⟨(a[0]!, a[1]!), (List.range ((a.size - 4) / 21)).map fun i => ⟨bx a (4 + 21*i), bx a (14 + 21*i), a[24 + 21*i]!⟩, a[2]!, a[3]!⟩ : Bb))
def sumF (n f : Nat) (A : Array Nat) : Float := ((List.range n).foldl (fun s i => s + A.getD (12*i+f) 0) 0).toFloat
/-- sums of dl and rs over the tiles of the ends left over by `region`, by kind of piece and record -/
def job (s : String) : IO Unit := do
  let w := (s.splitOn " ").toArray
  let (_, b) ← rdB w[0]!; let n := w[1]!.toNat!
  let tb := Tb.of tabV; let C := mkCell w[2]!.toNat! w[3]!.toNat!; let T := Sx.TU / n
  match Cd.of C with
  | none => IO.println "no cell"
  | some cd =>
    let mut S : Array (Float × Float) := Array.replicate 32 (0, 0)
    let mut Q : Array (Float × Nat) := Array.replicate 32 (0, 0)
    for x in b do for P in x.P do
      match Bx.of P.b with
      | none => pure ()
      | some X =>
        let nb := fun k q => match cd.ds[k]? with | some d => nbr d q | none => cd.ds.size
        let R := recs tabV tb cd (Bd.of X C) (Sx.TU / 64)
        let t := if P.b.a1 + P.b.a2 == 0 then 0 else if P.b.eY < 100 then 1 else 2
        let z := Array.replicate (12 * n + 2) 0
        let sc := 1.0 / (16 * T).toFloat / b.size.toFloat / 4096.0
        if wraps nb R then
          let A := (halfs n T P.w true n 0 z); S := S.modify (8*t + 6) fun (u, v) => (u + sumF n 8 A * sc, v + sumF n 9 A * sc)
        else
        let ⟨c, A, _⟩ := pairs n T P.w true nb R R.size 0 ⟨Array.replicate (2 * R.size) false, turn n P.w true 1 z, true⟩
        S := S.modify (8*t) fun (u, v) => (u + sumF n 8 A * sc, v + sumF n 9 A * sc)
        for k in [0:R.size] do
          let (A, _) := fin1 n T P.w true R c k (z, true)
          let kd := (R.getD k Rc.bad).kind
          S := S.modify (8*t + kd + 1) fun (u, v) => (u + sumF n 8 A * sc, v + sumF n 9 A * sc)
          Q := Q.modify (8*t + kd + 1) fun (u, v) => (u + P.w.toFloat / 65536 / b.size.toFloat, v + 1)
    let mut o := ""
    for t in [0,1,2] do for (k, nm) in [(0, "pairs"), (2, "linear"), (3, "tangent"), (4, "crude"), (7, "wrap")] do
      let k := if k == 7 then 6 else k
      let (u, v) := S.getD (8*t+k) (0,0); if u + v > 0.005 then o := o ++ s!"; {["blob","full","edge"].getD t ""} {nm} {u} rs {v} (weight {(Q.getD (8*t+k) (0,0)).1})"
    IO.println s!"{w[0]!.drop 27} n {n} r {C.rl.toFloat / 2^28}: dl in tiles{o}"
def mainE : IO Unit := do
  let f := (← IO.getEnv "JOBS").get!
  for s in (← IO.FS.lines f) do job s
#eval mainE
