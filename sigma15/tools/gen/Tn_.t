import Solutions.Sigma15.Ex.QRule
import Solutions.Sigma15.SxPRun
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
def main1 : IO Unit := do
  for s in (← IO.FS.lines (← IO.getEnv "JOBS").get!) do
    let w := (s.splitOn " ").toArray; let bx ← rdB w[0]!; let n (i : Nat) := w[i]!.toNat!
    let B : List (Bb × Bool) := (bx.B.toList.filter fun x => x.k.2 % 9 == 0).map fun x => (x, decide (x.k.1 < 3 * bx.ns))
    let tb := Tb.of tabV
    match Sx.strCK ⟨n 5, n 6, n 4⟩ tabV tb (n 1) (mkCell (n 2) (n 3)) B with
    | none => IO.println "refused"
    | some F =>
      let ks := (keysB B).toArray
      for i in [0:F.size] do
        let f := F.getD i ⟨#[],#[],#[],#[]⟩; let m (a : Array Int) : Float := (a.foldl (· + ·) 0).toNat.toFloat / 4096 / (n 1).toFloat
        let k := ks[i]!
        if m f.dl > 0 then IO.println s!"l {k.1.1} j {k.1.2} a {k.2} dl {m f.dl} rs {m f.rs} max {(f.dl.foldl max 0)} rsmax {(f.rs.foldl max 0)}"
#eval main1
