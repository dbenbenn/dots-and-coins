import StoreEq
import OneR24CB_l3
import OneR24BB
import OneR25BC
import OneR25BB
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option autoImplicit false
namespace SigmaFifteen.Sto
open Data
theorem uR24CB_l3 : (∀ c ∈ OneR24CB_l3.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ OneR24CB_l3.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (OneR24CB_l3.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := OneR24CB_l3.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem uR24BB : (∀ c ∈ OneR24BB.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ OneR24BB.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (OneR24BB.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := OneR24BB.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem uR25BC : (∀ c ∈ OneR25BC.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ OneR25BC.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (OneR25BC.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := OneR25BC.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem uR25BB : (∀ c ∈ OneR25BB.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ OneR25BB.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (OneR25BB.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := OneR25BB.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
def C10 : List (ℕ × ℕ) := OneR24CB_l3.C ++ OneR24BB.C ++ OneR25BC.C ++ OneR25BB.C
def S10 : List ℕ := OneR24CB_l3.S ++ OneR24BB.S ++ OneR25BC.S ++ OneR25BB.S
theorem c10 : ∀ c ∈ C10, Cell 12 One.b15 One.q15 raw.tab c.1 c.2 := by
  intro c hc; unfold C10 at hc
  simp only [List.mem_append] at hc
  rcases hc with (((h | h) | h) | h)
  · exact uR24CB_l3.1 c h
  · exact uR24BB.1 c h
  · exact uR25BC.1 c h
  · exact uR25BB.1 c h
theorem s10 : ∀ c ∈ S10, Strip 12 One.b15 One.q15 raw.tab c := by
  intro c hc; unfold S10 at hc
  simp only [List.mem_append] at hc
  rcases hc with (((h | h) | h) | h)
  · exact uR24CB_l3.2.1 c h
  · exact uR24BB.2.1 c h
  · exact uR25BC.2.1 c h
  · exact uR25BB.2.1 c h
end SigmaFifteen.Sto
#print axioms SigmaFifteen.Sto.c10
