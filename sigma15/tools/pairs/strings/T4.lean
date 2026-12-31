import Solutions.Sigma15.Ex.QRule
import Solutions.Sigma15.SxF3
set_option autoImplicit false
open SigmaFifteen SigmaFifteen.Num SigmaFifteen.Sx SigmaFifteen.Pr
/- times of the strings of a cell (all bins) and of the strings of the bound, real cells; one thread -/
def ms (a b : Nat) : Float := ((b - a) / 1000).toFloat / 1000
def go (s : String) (U ku : Nat) (g : GridD) (Kn : ℕ → Fin 2 → Fin 2 → ℤ) (d form : Bool) (BL : List BinC) (rs : List (Nat × Nat)) (ks : List Nat) : IO Unit := do
  let B := toB (BL.map (·, d))
  let tb := Tb.of tabV
  for (rc, rho) in rs do for k in ks do
    let (_, R) := mkSetup k U ku (g.L * g.ns) g.A g.ns g.V0 g.V1 Kn (keysB B) form
    let c : Cl := ⟨mkCell rc rho, none⟩
    let mut best := 1.0e9; let mut b2 := 1.0e9; let mut z := 0; let mut w := 0
    for i in [0:3] do
      let t0 ← IO.monoNanosNow
      let F := fineS tabV tb (4 * 2 ^ k + 0 * i) B c
      match F with
      | none => IO.println s!"{s} {rc} refused, tiles {4*2^k}"
      | some F =>
        z := F.size
        let t1 ← IO.monoNanosNow
        let S := cellF (2 ^ k) 4 U (keysB B) F R
        match S with
        | none => IO.println s!"{s} {rc} bound refused, tiles {4*2^k}"
        | some S =>
          w := S.size
          let t2 ← IO.monoNanosNow
          best := min best (ms t0 t1); b2 := min b2 (ms t1 t2)
    IO.println s!"{s} r {rc.toFloat / 2^28} n {2^k} tiles {4*2^k} strings {z}: {best} ms; bound strings {w}: {b2} ms"
def cells := [(5368709, 57985), (26843546, 289913), (134217728, 362391), (622931319, 1681918), (2496449741, 2147487), (5368709120, 2147487), (10737418240, 2147487), (5368709, 14499), (26843546, 72481), (134217728, 90600), (622931319, 420482), (2496449741, 536874), (5368709120, 536874), (10737418240, 536874)]
#eval go "N" 2048 356137868 H8_1_1_4.g FS.Kn false false H8_1_1_4.Bs cells [9, 10, 11, 12]
#eval go "DN" 2048 1474405423 H8_1_1_4.g FS.Kn true true H8_1_1_4.Bs (cells.take 7) [9, 11]
