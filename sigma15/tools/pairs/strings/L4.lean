import Solutions.Sigma15.Ex.QRule
import Solutions.Sigma15.SxF3
import Solutions.Sigma15.Ex.CF
import Solutions.Sigma15.Ex.CN
open SigmaFifteen SigmaFifteen.Num SigmaFifteen.Sx SigmaFifteen.Pr
def go (s : String) (ku : Nat) (Kn : ℕ → Fin 2 → Fin 2 → ℤ) (g : GridD) (L : List (BinC × Bool)) (form : Bool) (C C' : Num.Cell) (k K U : Nat) : IO Unit := do
  let tb := Tb.of tabV; let B := toB L
  let (Z, R) := mkSetup k U ku (g.L * g.ns) g.A g.ns g.V0 g.V1 Kn (keysB B) form
  let E : Env := ⟨tabV, g.L * g.ns, g.A, g.ns, g.V1, Kn, K, B, B, R, R⟩
  let u := 60000.0 * ku.toFloat / (1099511627776.0 * 1048576.0) / ((2 ^ k * U * U : Nat).toFloat)
  match cellX Z E tb ⟨C, none⟩, cellY Z E tb ⟨C', none⟩ with
  | some (X, c0, c1), some Y =>
    let T := Z.t X Y; let ro := Pr.rangeOK Z.P X Y; let m (a : Array Int) := Float.ofInt (a.foldl (· + ·) 0) / a.size.toFloat * u
    IO.println s!"{s} n {2^k} K {K} U {U}: mean of the four tables {m T.1} range {ro}; caps {Float.ofInt c0 * u}"
  | _, _ => IO.println s!"{s} {k} {K} {U} refused"
#eval for (k,U) in [(11,2048),(11,1024),(12,1448),(12,1024),(12,724),(12,512)] do go "far width/4" 356137868 FS.Kn CF.g CF.L false (mkCell 9967008481 536871) (mkCell 7228966830 536871) k 4 U
#eval for (k,U) in [(11,2048),(11,1024),(12,1448),(12,1024),(12,724),(12,512)] do go "far width/16" 356137868 FS.Kn CF.g CF.L false (mkCell 9967008481 134217) (mkCell 7228966830 134217) k 4 U
#eval for (k,U) in [(11,2048),(11,1024),(12,1448),(12,1024),(12,724),(12,512)] do go "near width/4" 1474405423 NS.Kn CN.g CN.L true (mkCell 2501818450 134218) (mkCell 1111322788 134218) k 4 U
#eval for (k,U) in [(11,2048),(11,1024),(12,1448),(12,1024),(12,724),(12,512)] do go "near width/16" 1474405423 NS.Kn CN.g CN.L true (mkCell 2501818450 33554) (mkCell 1111322788 33554) k 4 U
