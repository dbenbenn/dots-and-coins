import Store
import SetF11b
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
/-! REHEARSAL: the table is raised by 7 everywhere; the theorem is about this raised table, not about the one of the certificate -/
namespace SigmaFifteen.Sto.PairR1
open Data
def R : Raw := { raw with oT := 163840 }
def XS : List Side := [⟨472, 0, 8, false, [0, 128, 256]⟩, ⟨472, 1, 8, false, [0, 128, 256]⟩, ⟨472, 2, 8, false, [0, 128, 256]⟩, ⟨472, 3, 8, false, [0, 128, 256]⟩, ⟨472, 4, 8, false, [0, 128, 256]⟩, ⟨472, 5, 8, false, [0, 128, 256]⟩, ⟨472, 6, 8, false, [0, 128, 256]⟩, ⟨472, 7, 8, false, [0, 128, 256]⟩]
def YS : List Side := [⟨431, 0, 8, false, [0, 128, 256]⟩, ⟨431, 1, 8, false, [0, 128, 256]⟩, ⟨431, 2, 8, false, [0, 128, 256]⟩, ⟨431, 3, 8, false, [0, 128, 256]⟩, ⟨431, 4, 8, false, [0, 128, 256]⟩, ⟨431, 5, 8, false, [0, 128, 256]⟩, ⟨431, 6, 8, false, [0, 128, 256]⟩, ⟨431, 7, 8, false, [0, 128, 256]⟩]
def J : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (6, 6), (6, 7), (7, 0), (7, 1), (7, 2), (7, 3), (7, 4), (7, 5), (7, 6), (7, 7)]
def C : List (ℕ × ℕ) := [(472, 431)]
theorem ok : fileB R.tab SetF11b.Z SetF11b.E SetF11b.o 1048576 XS YS J C [] = true := by native_decide
theorem cells : ∀ c ∈ C, Cell 12 One.b15 One.q15 R.tab c.1 c.2 := (SetF11b.file ok).1
end SigmaFifteen.Sto.PairR1
#print axioms SigmaFifteen.Sto.PairR1.cells
