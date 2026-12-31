import Solutions.Sigma15.Ex.QRule
import Solutions.Sigma15.SxF3
open SigmaFifteen SigmaFifteen.Num SigmaFifteen.Sx SigmaFifteen.Pr
def rss : IO Nat := do let s ← IO.FS.readFile "/proc/self/statm"; return ((s.splitOn " ").getD 1 "0").toNat! * 4 / 1024
def go (s : String) (ku k : Nat) (Kn : ℕ → Fin 2 → Fin 2 → ℤ) (d form : Bool) (N : Nat) : IO Unit := do
  let g := H8_1_1_4.g; let B := toB (H8_1_1_4.Bs.map (·, d)); let tb := Tb.of tabV
  let (Z, R) := mkSetup k 2048 ku (g.L * g.ns) g.A g.ns g.V0 g.V1 Kn (keysB B) form
  let E : Env := ⟨tabV, g.L * g.ns, g.A, g.ns, g.V1, Kn, 4, B, B, R, R⟩
  let m0 ← rss
  let mut A := #[]
  for i in [0:N] do A := A.push (cellX Z E tb ⟨mkCell (2496449741 + 1073744 * i) 536872, none⟩)
  let m1 ← rss
  let mut A2 := #[]
  for i in [0:N] do A2 := A2.push (cellY Z E tb ⟨mkCell (2496449741 + 1073744 * i) 536872, none⟩)
  let m2 ← rss
  IO.println s!"{s} n {2^k}: X {A.all (·.isSome)} {(m1-m0).toFloat / N.toFloat} MB, Y {A2.all (·.isSome)} {(m2-m1).toFloat / N.toFloat} MB per cell"
#eval go "N" 356137868 9 FS.Kn false false 60
#eval go "DN form" 1474405423 9 FS.Kn true true 40
#eval go "DN form" 1474405423 11 FS.Kn true true 15
