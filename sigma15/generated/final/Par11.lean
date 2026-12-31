import StoreEq
import Skip
import OneP7_5
import OneP7_1
import OneP9_1
import OneP9_3
import OneP9_0
import OneP9_7
import OneP9_5
import OneP9_2
import OneR12DCb
import OneR12CA
import OneR11DE2c
import OneR16b_l4
import OneR16a_l2
import OneR16c_l3
import OneR16d_l4
import OneR17CB
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option autoImplicit false
namespace SigmaFifteen.Sto
open Data
theorem vP7_5 : ∀ k ∈ OneP7_5.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP7_5.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP7_1 : ∀ k ∈ OneP7_1.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP7_1.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP9_1 : ∀ k ∈ OneP9_1.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP9_1.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP9_3 : ∀ k ∈ OneP9_3.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP9_3.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP9_0 : ∀ k ∈ OneP9_0.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP9_0.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP9_7 : ∀ k ∈ OneP9_7.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP9_7.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP9_5 : ∀ k ∈ OneP9_5.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP9_5.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP9_2 : ∀ k ∈ OneP9_2.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP9_2.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vR12DCb : ∀ k ∈ (allS false OneR12DCb.K OneR12DCb.L PK1), Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := runF_part_skip SetDC3.rect (T := OneR12DCb.T) rfl OneR12DCb.h1 OneR12DCb.h2 OneR12DCb.h3 eqY eqO eqS (Slice.le_ok (by native_decide)) (by native_decide)
theorem vR12CA : ∀ k ∈ OneR12CA.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneR12CA.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vR11DE2c : ∀ k ∈ OneR11DE2c.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneR11DE2c.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vR16b_l4 : ∀ k ∈ OneR16b_l4.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneR16b_l4.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vR16a_l2 : ∀ k ∈ OneR16a_l2.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneR16a_l2.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vR16c_l3 : ∀ k ∈ OneR16c_l3.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneR16c_l3.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vR16d_l4 : ∀ k ∈ OneR16d_l4.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneR16d_l4.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vR17CB : ∀ k ∈ OneR17CB.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneR17CB.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
def KP11 : List (RK × Bool × Bool) := (OneP7_5.P) ++ (OneP7_1.P) ++ (OneP9_1.P) ++ (OneP9_3.P) ++ (OneP9_0.P) ++ (OneP9_7.P) ++ (OneP9_5.P) ++ (OneP9_2.P) ++ (allS false OneR12DCb.K OneR12DCb.L PK1) ++ (OneR12CA.P) ++ (OneR11DE2c.P) ++ (OneR16b_l4.P) ++ (OneR16a_l2.P) ++ (OneR16c_l3.P) ++ (OneR16d_l4.P) ++ (OneR17CB.P)
theorem pKP11 : ∀ k ∈ KP11, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := by
  intro k hk; unfold KP11 at hk
  simp only [List.mem_append] at hk
  rcases hk with (((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact vP7_5 k h
  · exact vP7_1 k h
  · exact vP9_1 k h
  · exact vP9_3 k h
  · exact vP9_0 k h
  · exact vP9_7 k h
  · exact vP9_5 k h
  · exact vP9_2 k h
  · exact vR12DCb k h
  · exact vR12CA k h
  · exact vR11DE2c k h
  · exact vR16b_l4 k h
  · exact vR16a_l2 k h
  · exact vR16c_l3 k h
  · exact vR16d_l4 k h
  · exact vR17CB k h
end SigmaFifteen.Sto
