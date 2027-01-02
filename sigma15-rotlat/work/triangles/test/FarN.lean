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
@[noinline] def lo : Nat := ((List.range (cert.X.size - 1)).filter fun i => 28 * 268435456 ≤ cert.X[i + 1]!).headD 0
@[noinline] def testD : Dat := farDat raw.tab cert lo
theorem t23 : far23 testD cert Low.farC = true := by native_decide
theorem t1 : far1 testD cert Low.farC lo 637 = true := by native_decide
theorem f1 : far1 testD cert Data.farC lo 637 = false := by native_decide
#print axioms t1
