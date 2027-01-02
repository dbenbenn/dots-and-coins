import StrDC2_49
import Solutions.Sigma15.StoX
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.OneDC2_49
open Data
def C : List (ℕ × ℕ) := L.flatMap Chunk.C ++ dat.D
def S : List ℕ := L.flatMap Chunk.S ++ dat.DS
def co : Bool := L.any Chunk.co
def ks : List RK := keysF true K L
def P : List (RK × Bool × Bool) := allF true K L
#eval writeK "/home/claude/jobs/sigma15-pairs-b/row/DC2_49" ks U
def rowN : Array ℕ := nat_files% "/home/claude/jobs/sigma15-pairs-b/row/DC2_49.row" 0 1118208 227
@[noinline] def d : Array (Thunk ByteArray) := thunks 1118208 rowN
theorem h1 : globF true T SetDC2.Z SetDC2.E K L dat.D dat.DS = true := by native_decide
theorem h2 : U.all (fun u => u.2) = true := by native_decide
theorem h3 : leLit d U = true := by native_decide
theorem use {Q : Tab} (e1 : Q.Y = rawB.tab.Y) (e2 : Q.oT = rawB.tab.oT) (e4 : Q.sp = rawB.tab.sp) (h : sl.le Q = true) (h4 : leK d Q ks = true) :
    (∀ c ∈ C, Cell 12 One.b15 One.q15 Q c.1 c.2) ∧ (∀ c ∈ S, Strip 12 One.b15 One.q15 Q c) ∧ (co = true → Part 12 One.b15 One.q15 Q 0 0 0 0 true true) :=
  runF_ok SetDC2.rect (T := T) rfl h1 h2 h3 e1 e2 e4 (Slice.le_ok h) h4
theorem parts {Q : Tab} (e1 : Q.Y = rawB.tab.Y) (e2 : Q.oT = rawB.tab.oT) (e4 : Q.sp = rawB.tab.sp) (h : sl.le Q = true) (h4 : leK d Q ks = true) : ∀ k ∈ P, Part 12 One.b15 One.q15 Q k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 :=
  runF_part SetDC2.rect (T := T) rfl h1 h2 h3 e1 e2 e4 (Slice.le_ok h) h4
end SigmaFifteen.Sto.OneDC2_49
#print axioms SigmaFifteen.Sto.OneDC2_49.use
