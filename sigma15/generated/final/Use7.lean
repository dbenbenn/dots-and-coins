import StoreEq
import OneP9_3
import OneP9_0
import OneP9_7
import OneP9_5
import OneP9_2
import OneR12CA
import OneR11DE2c
import OneR16b_l4
import OneR16a_l2
import OneR16c_l3
import OneR16d_l4
import OneR17CB
import OneR17BB
import OneR17DC_l2
import OneR17DCx_l2
import OneR17DE3x_l2
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option autoImplicit false
namespace SigmaFifteen.Sto
open Data
theorem uP9_3 : (∀ c ∈ OneP9_3.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ OneP9_3.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (OneP9_3.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := OneP9_3.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem uP9_0 : (∀ c ∈ OneP9_0.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ OneP9_0.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (OneP9_0.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := OneP9_0.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem uP9_7 : (∀ c ∈ OneP9_7.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ OneP9_7.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (OneP9_7.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := OneP9_7.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem uP9_5 : (∀ c ∈ OneP9_5.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ OneP9_5.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (OneP9_5.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := OneP9_5.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem uP9_2 : (∀ c ∈ OneP9_2.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ OneP9_2.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (OneP9_2.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := OneP9_2.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem uR12CA : (∀ c ∈ OneR12CA.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ OneR12CA.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (OneR12CA.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := OneR12CA.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem uR11DE2c : (∀ c ∈ OneR11DE2c.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ OneR11DE2c.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (OneR11DE2c.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := OneR11DE2c.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem uR16b_l4 : (∀ c ∈ OneR16b_l4.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ OneR16b_l4.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (OneR16b_l4.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := OneR16b_l4.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem uR16a_l2 : (∀ c ∈ OneR16a_l2.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ OneR16a_l2.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (OneR16a_l2.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := OneR16a_l2.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem uR16c_l3 : (∀ c ∈ OneR16c_l3.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ OneR16c_l3.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (OneR16c_l3.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := OneR16c_l3.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem uR16d_l4 : (∀ c ∈ OneR16d_l4.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ OneR16d_l4.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (OneR16d_l4.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := OneR16d_l4.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem uR17CB : (∀ c ∈ OneR17CB.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ OneR17CB.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (OneR17CB.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := OneR17CB.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem uR17BB : (∀ c ∈ OneR17BB.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ OneR17BB.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (OneR17BB.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := OneR17BB.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem uR17DC_l2 : (∀ c ∈ OneR17DC_l2.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ OneR17DC_l2.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (OneR17DC_l2.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := OneR17DC_l2.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem uR17DCx_l2 : (∀ c ∈ OneR17DCx_l2.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ OneR17DCx_l2.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (OneR17DCx_l2.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := OneR17DCx_l2.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem uR17DE3x_l2 : (∀ c ∈ OneR17DE3x_l2.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ OneR17DE3x_l2.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (OneR17DE3x_l2.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := OneR17DE3x_l2.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
def C7 : List (ℕ × ℕ) := OneP9_3.C ++ OneP9_0.C ++ OneP9_7.C ++ OneP9_5.C ++ OneP9_2.C ++ OneR12CA.C ++ OneR11DE2c.C ++ OneR16b_l4.C ++ OneR16a_l2.C ++ OneR16c_l3.C ++ OneR16d_l4.C ++ OneR17CB.C ++ OneR17BB.C ++ OneR17DC_l2.C ++ OneR17DCx_l2.C ++ OneR17DE3x_l2.C
def S7 : List ℕ := OneP9_3.S ++ OneP9_0.S ++ OneP9_7.S ++ OneP9_5.S ++ OneP9_2.S ++ OneR12CA.S ++ OneR11DE2c.S ++ OneR16b_l4.S ++ OneR16a_l2.S ++ OneR16c_l3.S ++ OneR16d_l4.S ++ OneR17CB.S ++ OneR17BB.S ++ OneR17DC_l2.S ++ OneR17DCx_l2.S ++ OneR17DE3x_l2.S
theorem c7 : ∀ c ∈ C7, Cell 12 One.b15 One.q15 raw.tab c.1 c.2 := by
  intro c hc; unfold C7 at hc
  simp only [List.mem_append] at hc
  rcases hc with (((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact uP9_3.1 c h
  · exact uP9_0.1 c h
  · exact uP9_7.1 c h
  · exact uP9_5.1 c h
  · exact uP9_2.1 c h
  · exact uR12CA.1 c h
  · exact uR11DE2c.1 c h
  · exact uR16b_l4.1 c h
  · exact uR16a_l2.1 c h
  · exact uR16c_l3.1 c h
  · exact uR16d_l4.1 c h
  · exact uR17CB.1 c h
  · exact uR17BB.1 c h
  · exact uR17DC_l2.1 c h
  · exact uR17DCx_l2.1 c h
  · exact uR17DE3x_l2.1 c h
theorem s7 : ∀ c ∈ S7, Strip 12 One.b15 One.q15 raw.tab c := by
  intro c hc; unfold S7 at hc
  simp only [List.mem_append] at hc
  rcases hc with (((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact uP9_3.2.1 c h
  · exact uP9_0.2.1 c h
  · exact uP9_7.2.1 c h
  · exact uP9_5.2.1 c h
  · exact uP9_2.2.1 c h
  · exact uR12CA.2.1 c h
  · exact uR11DE2c.2.1 c h
  · exact uR16b_l4.2.1 c h
  · exact uR16a_l2.2.1 c h
  · exact uR16c_l3.2.1 c h
  · exact uR16d_l4.2.1 c h
  · exact uR17CB.2.1 c h
  · exact uR17BB.2.1 c h
  · exact uR17DC_l2.2.1 c h
  · exact uR17DCx_l2.2.1 c h
  · exact uR17DE3x_l2.2.1 c h
end SigmaFifteen.Sto
#print axioms SigmaFifteen.Sto.c7
