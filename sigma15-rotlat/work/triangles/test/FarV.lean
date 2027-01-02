import StoreCert
import FarFt
import FarLowB
open SigmaFifteen SigmaFifteen.Sto SigmaFifteen.Sto.Data SigmaFifteen.Tri SigmaFifteen.Tri.K SigmaFifteen.FarR
/-- the data of the check with the rows of the pair table for nodes from the cell of 28 on only (the others are not read when the larger near side is at least 28) -/
def farDat (Q : Tab) (I : Inp) (lo : Nat) : Dat :=
  let lN := I.lN; let lT := I.lT; let tv := Q.tv
  let K := I.c.mkK (67108864 - I.oT)
  { m := I.X.size, X := I.X, C := mkC, F := tri I.X.size fun i => if i < lo then Array.replicate (i + 1) #[] else mkRows I.c.N I.Y I.X lN lT K tv i
    G := #[], M := mkM I.c I.X lN I.V, Z := Q.raise I.X lT, T := I.thr.toNat }
def shift (C : FarC) (d : Int) : FarC := { C with t1 := C.t1 + d, t3 := C.t3 + d, E := C.E.map fun c => (c.1, c.2.1, c.2.2 + d) }
def one (D : Dat) (I : Inp) (C : FarC) : List (Nat × Nat) :=
  let P := C.mkPn I; let K := C.k1 I
  ((List.range (D.m - 1)).map fun i => Task.spawn fun _ => ((List.range (i + 1)).filter fun j => !(Nat.ble (D.X[i+1]! + D.X[j+1]!) (56 * 268435456) || go1 D P C K 24 ⟨i, 0, 0⟩ ⟨j, 0, 0⟩)).map fun j => (i, j)).flatMap Task.get
def go : IO Unit := do
  let I := cert; let lo := ((List.range (I.X.size - 1)).filter fun i => 28 * 268435456 ≤ I.X[i + 1]!).headD 0
  let D := farDat raw.tab I lo
  let f := fun x : Nat => (D.X[x]!).toFloat / 268435456
  for (nm, C) in [("SPEC", Data.farC), ("low", Low.farC), ("low + .25", shift Low.farC 16384), ("low + .32", shift Low.farC 20972)] do
    let t0 ← IO.monoMsNow
    let l := one D I C
    IO.println s!"{nm}: one far side: {l.length} failing pairs {(l.take 40).map fun x => (f x.1, f x.2)}"
    let bad := (List.range (D.m - 1)).filter fun i => !go2 D (C.mkPn I) C (C.k2 I) 13 ⟨i, 0, 0⟩
    IO.println s!"  far23 {far23 D I C}; two far sides {bad.map f}; {(← IO.monoMsNow) - t0} ms"
#eval go
