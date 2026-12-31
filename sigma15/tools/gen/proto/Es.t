import Solutions.Sigma15.SxF3
import Solutions.Sigma15.Ex.QRule
import NAME
open SigmaFifteen SigmaFifteen.Num SigmaFifteen.Sx SigmaFifteen.Pr
def nums (s : String) : Array Nat := ((s.splitOn " ").filterMap String.toNat?).toArray
def rdB (f : String) : IO (Nat × Array Bb) := do
  let L ← IO.FS.lines f
  let bx (a : Array Nat) (o : Nat) : Box := ⟨a[o]!, a[o+1]!, a[o+2]!, a[o+3]!, a[o+4]!, a[o+5]!, a[o+6]!, a[o+7]!, a[o+8]!, a[o+9]!⟩
  return ((nums L[0]!)[1]!, (L.extract 2 L.size).map fun s =>
    let a := nums s
    (⟨(a[0]!, a[1]!), (List.range ((a.size - 4) / 21)).map fun i => ⟨bx a (4 + 21*i), bx a (14 + 21*i), a[24 + 21*i]!⟩, a[2]!, a[3]!⟩ : Bb))
/-- job: file n rc rho form ; a line per string: l j a (1 N, 0 D), sums of dl and rs in 1/4096 -/
def job (s : String) (h : IO.FS.Handle) : IO Unit := do
  let w := (s.splitOn " ").toArray
  let (ns, b) ← rdB w[0]!; let n := w[1]!.toNat!
  let B := b.toList.map fun x => (x, w[4]! == "1" && decide (x.k.1 < 3 * ns))
  let tb := Tb.of tabV
  let t0 ← IO.monoMsNow
  let sub := ((← IO.getEnv "SUB").getD "1").toNat!; let rc := w[2]!.toNat!; let rh := w[3]!.toNat!
  match SigmaFifteen.NAME.fineM tabV tb n B (rc - rh) (rc + rh) sub with
  | none => h.putStrLn "refused"
  | some F =>
    let K := (keysB B).toArray; let mut o := ""
    for i in [0:F.size] do
      let f := F.getD i ⟨#[], #[], #[], #[]⟩; let k := K[i]!; let m (a : Array Int) := a.foldl (· + ·) 0
      o := o ++ s!"{k.1.1},{k.1.2},{k.2},{m f.dl},{m f.rs} "
    h.putStrLn s!"{(← IO.monoMsNow) - t0} {o}"
def mainE : IO Unit := do
  let f := (← IO.getEnv "JOBS").get!
  let h ← IO.FS.Handle.mk (f ++ ".NAME" ++ ((← IO.getEnv "SUB").getD "")) .write
  for s in (← IO.FS.lines f) do job s h; h.flush
#eval mainE
