import Solutions.Sigma15.Ex.NS
import Solutions.Sigma15.Ex.Nc
import Solutions.Sigma15.Ex.Nd
import Solutions.Sigma15.Ex.FS
import Solutions.Sigma15.Ex.Fa
import Solutions.Sigma15.Ex.Fb
import Solutions.Sigma15.SxPRun
set_option autoImplicit false
open SigmaFifteen SigmaFifteen.Num SigmaFifteen.Sx SigmaFifteen.Pr
def bb (d : Bool) (b : BinC) : Bb × Bool := (⟨(b.l, b.j), b.P.map fun p => ⟨p.b, p.bM, p.w⟩, b.ew, b.et⟩, d)
def rat (Z : Setup) (x : Int) : Float := Float.ofInt x / ((2 ^ Z.P.k : Nat) * (Z.U * Z.U : Nat) : Nat).toFloat
def ms (a b : Nat) : Float := ((b - a) / 1000).toFloat / 1000
def go (s : String) (k U ku : Nat) (g : GridD) (Kn : ℕ → Fin 2 → Fin 2 → ℤ) (d form : Bool) (BL : List BinC) (C C' : Num.Cell) (S S' : List ℕ) : IO Unit := do
  let B := BL.map (bb d)
  let mut base : Array Int := #[]
  for (K, st) in [(1, true), (1, false), (2, false), (4, false)] do
    let (Z, R) := mkSetup k U ku (g.L * g.ns) g.A g.ns g.V0 g.V1 Kn (keysB B) form
    let E : Env := ⟨tabV, g.L * g.ns, g.A, g.ns, g.V1, Kn, K, B, B, R, R⟩
    let tb := Tb.of tabV
    let c : Cl := ⟨C, if st then some S else none⟩; let c' : Cl := ⟨C', if st then some S' else none⟩
    let t0 ← IO.monoNanosNow
    let F := fineS E.tab tb (K * 2 ^ k) B c
    let t1 ← IO.monoNanosNow
    let some F := F | IO.println "strings refused"; return
    let t2 ← IO.monoNanosNow
    let some S := cellF (2 ^ k) K U (keysB B) F R | IO.println "strings of the bound refused"; return
    let t3 ← IO.monoNanosNow
    let (some (X, c0, c1), some Y) := (cellX Z E tb c, cellY Z E tb c') | IO.println "refused"; return
    let T := Z.t X Y
    let t4 ← IO.monoNanosNow
    if base.isEmpty then base := T.1
    let mx := T.1.foldl max (-10^30); let mn := T.1.foldl min (10^30)
    let mut su := 0.0; let mut dm := -1.0e9; let mut dn := 1.0e9
    for i in [0:2^k] do let x := rat Z (T.1[i]! - base[i]!); su := su + x; dm := max dm x; dn := min dn x
    IO.println s!"{s} n {2^k} K {K} stored {st}: table from {rat Z mn} to {rat Z mx}, minus the first one: mean {su / (2^k:Nat).toFloat}, {dn} to {dm}; caps {rat Z c0} {rat Z c1}; range {rangeOK Z.P X Y}; {F.size} strings {ms t0 t1} ms, {S.size} of the bound {ms t2 t3} ms, both cells and pair {ms t3 t4} ms"
#eval go "Nc Nd" 9 2048 1474405423 H8_1_2_2.g NS.Kn true true H8_1_2_2.Bs Nc.C Nd.C Nc.S Nd.S
#eval go "Fa Fb" 9 2048 356137868 H8_1_1_4.g FS.Kn false false H8_1_1_4.Bs Fa.C Fb.C Fa.S Fb.S
#eval go "Nc Nd" 10 2048 1474405423 H8_1_2_2.g NS.Kn true true H8_1_2_2.Bs Nc.C Nd.C Nc.S Nd.S
