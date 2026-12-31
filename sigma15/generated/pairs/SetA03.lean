import Solutions.Sigma15.StoX
import GridF128_12
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.SetA03
open Num Pr Sx
def g : GridD := GridF128_12.g
def V : Array (ℕ × ℕ) := g.arr
def der : BinC → Bool := fun b => decide (b.l < 3 * g.ns)
def L : List (BinC × Bool) := GridF128_12.Bs.map fun b => (b, der b)
def B : List (Bb × Bool) := toB L
def ks : List Key := keysB B
def ZR : Setup × List Src := mkSetup 8 1024 737202711 (g.L * g.ns) g.A g.ns (arV0 V g.A) (arV1 V g.A) NS.Kn ks true
def Z : Setup := ZR.1
def E : Env := ⟨tabV, g.L * g.ns, g.A, g.ns, arV1 V g.A, NS.Kn, 4, B, B, ZR.2, ZR.2, ⟨1, 16, 100⟩, ⟨1, 16, 100⟩⟩
def o : ℕ := 2 ^ 60
@[noinline] def zB : Bool := Z.ok (g.L * g.ns) g.A g.ns (arV0 V g.A) (arV1 V g.A) NS.Kn && keysOK V g.A (g.L * g.ns) ks
theorem zB_ok : zB = true := by native_decide
theorem e1 : E.n1 = g.L * g.ns := rfl
theorem e2 : E.n2 = g.A := rfl
theorem e3 : E.ns = g.ns := rfl
theorem e4 : E.V1 = arV1 V g.A := rfl
theorem e5 : E.Kn = NS.Kn := rfl
theorem e6 : E.tab = tabV := rfl
theorem eB : E.B = B := by simp only [E]
theorem eB' : E.B' = B := by simp only [E]
theorem gL : g.L = 12 := rfl
theorem gd : g.bd = One.b15 := by funext l; simp [GridD.bd, One.b15, g, GridF128_12.g, gridW] <;> ring
theorem file {Q : Tab} {XS YS : List Side} {J C : List (ℕ × ℕ)} {S : List ℕ} {co : Bool} (h : fileB Q Z E o 1048576 XS YS J C S co = true) :
    (∀ c ∈ C, Cell 12 One.b15 One.q15 Q c.1 c.2) ∧ (∀ c ∈ S, Strip 12 One.b15 One.q15 Q c) ∧ (co = true → Part 12 One.b15 One.q15 Q 0 0 0 0 true true) :=
  @file_set g GridF128_12.vol gL gd V rfl GridF128_12.Bs GridF128_12.good der L rfl B rfl ks rfl (Bool.and_eq_true_iff.1 zB_ok).2 Z (Bool.and_eq_true_iff.1 zB_ok).1 E e1 e2 e3 e4 e5 e6 eB eB' o Q XS YS J C S co h
theorem rect : Rect g One.q15 Z E o :=
  rect_set (g := g) GridF128_12.vol gL gd (V := V) rfl (Bs := GridF128_12.Bs) GridF128_12.good (der := der) (L := L) rfl (B := B) rfl (ks := ks) rfl (Bool.and_eq_true_iff.1 zB_ok).2 (Bool.and_eq_true_iff.1 zB_ok).1 e1 e2 e3 e4 e5 e6 eB eB'
end SigmaFifteen.Sto.SetA03
#print axioms SigmaFifteen.Sto.SetA03.file
