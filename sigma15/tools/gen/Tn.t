import Solutions.Sigma15.Ex.QRule
import Solutions.Sigma15.SxF3
import Solutions.Sigma15.SxPMrg
open SigmaFifteen SigmaFifteen.Num SigmaFifteen.Sx SigmaFifteen.Pr
structure BF where
  nu : Nat
  ns : Nat
  V : Array Nat
  B : Array Bb
def nums (s : String) : Array Nat := ((s.splitOn " ").filterMap String.toNat?).toArray
def rdB (f : String) : IO BF := do
  let L ← IO.FS.lines f
  let h := nums L[0]!
  let V := nums L[1]!
  let bx (a : Array Nat) (o : Nat) : Box := ⟨a[o]!, a[o+1]!, a[o+2]!, a[o+3]!, a[o+4]!, a[o+5]!, a[o+6]!, a[o+7]!, a[o+8]!, a[o+9]!⟩
  let B := (L.extract 2 L.size).map fun s =>
    let a := nums s
    (⟨(a[0]!, a[1]!), (List.range ((a.size - 4) / 21)).map fun i => ⟨bx a (4 + 21*i), bx a (14 + 21*i), a[24 + 21*i]!⟩, a[2]!, a[3]!⟩ : Bb)
  return ⟨h[0]!, h[1]!, V, B⟩
/-- job line: file N rc rho tol -/
def main1 : IO Unit := do
  for s in (← IO.FS.lines (← IO.getEnv "JOBS").get!) do
    let w := (s.splitOn " ").toArray; let bx ← rdB w[0]!; let n (i : Nat) := w[i]!.toNat!
    let B : List (Bb × Bool) := ((bx.B.toList.zipIdx.filter fun x => x.2 % 4 == 0).map Prod.fst).map fun x => (x, decide (x.k.1 < 3 * bx.ns))
    let tb := Tb.of tabV
    let t0 ← IO.monoNanosNow
    let F := Sx.strCK ⟨n 5, 10, n 4⟩ tabV tb (n 1) (mkCell (n 2) (n 3)) B
    let m (g : Fs → Array Int) : Float := match F with | some F => (F.foldl (fun s f => s + (g f).foldl (· + ·) 0) (0 : Int)).toNat.toFloat / (F.size * n 1).toFloat / 4096.0 | none => -1
    let a : Float := m Fs.dl
    if a < 0 then IO.println "refused"
    let t1 ← IO.monoNanosNow
    IO.println s!"NAME {s.drop 30} time {(t1 - t0) / 1000000} ms dl {a} rs {m Fs.rs}"
#eval main1
