import Solutions.Sigma15.StoJ
import Use0
import Use1
import Use2
import Use3
import Use4
import Use5
import Use6
import Use7
import Use8
import Use9
import Use10
import Use11
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option autoImplicit false
namespace SigmaFifteen.Sto
open Data
theorem covC : covA (C0 ++ C1 ++ C2 ++ C3 ++ C4 ++ C5 ++ C6 ++ C7 ++ C8 ++ C9 ++ C10 ++ C11) 548 = true := by native_decide
theorem covS : covL (S0 ++ S1 ++ S2 ++ S3 ++ S4 ++ S5 ++ S6 ++ S7 ++ S8 ++ S9 ++ S10 ++ S11) 548 = true := by native_decide
theorem size : raw.Y.size = 549 := by native_decide
theorem pairs_all : ∀ c c', c' ≤ c → c + 1 < raw.Y.size → Cell 12 One.b15 One.q15 raw.tab c c' := fun c c' h1 h2 => by
  have h := covA_ok covC c c' h1 (Nat.lt_of_succ_lt_succ (Nat.lt_of_lt_of_eq h2 size))
  simp only [List.mem_append] at h
  rcases h with (((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact c0 (c, c') h
  · exact c1 (c, c') h
  · exact c2 (c, c') h
  · exact c3 (c, c') h
  · exact c4 (c, c') h
  · exact c5 (c, c') h
  · exact c6 (c, c') h
  · exact c7 (c, c') h
  · exact c8 (c, c') h
  · exact c9 (c, c') h
  · exact c10 (c, c') h
  · exact c11 (c, c') h
theorem strips_all : ∀ c, c + 1 < raw.Y.size → Strip 12 One.b15 One.q15 raw.tab c := fun c h2 => by
  have h := covL_ok covS c (Nat.lt_of_succ_lt_succ (Nat.lt_of_lt_of_eq h2 size))
  simp only [List.mem_append] at h
  rcases h with (((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact s0 c h
  · exact s1 c h
  · exact s2 c h
  · exact s3 c h
  · exact s4 c h
  · exact s5 c h
  · exact s6 c h
  · exact s7 c h
  · exact s8 c h
  · exact s9 c h
  · exact s10 c h
  · exact s11 c h
end SigmaFifteen.Sto
