import StoreEq
import Skip
import OneP5DE2
import OneP6CA2
import OneP6DD4
import OneP6DD2
import OneP7_3
import OneP7_19
import OneP7_0
import OneP7_10
import OneP7_16
import OneR11BA
import OneR11CB2
import OneR11BB3z
import OneR11BB4za
import OneR11BB3
import OneR11CB3y_l2
import OneR11BB4zb_l2
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option autoImplicit false
namespace SigmaFifteen.Sto
open Data
theorem vP5DE2 : ∀ k ∈ OneP5DE2.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP5DE2.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP6CA2 : ∀ k ∈ OneP6CA2.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP6CA2.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP6DD4 : ∀ k ∈ OneP6DD4.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP6DD4.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP6DD2 : ∀ k ∈ OneP6DD2.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP6DD2.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP7_3 : ∀ k ∈ OneP7_3.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP7_3.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP7_19 : ∀ k ∈ OneP7_19.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP7_19.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP7_0 : ∀ k ∈ OneP7_0.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP7_0.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP7_10 : ∀ k ∈ OneP7_10.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP7_10.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP7_16 : ∀ k ∈ OneP7_16.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP7_16.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vR11BA : ∀ k ∈ OneR11BA.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneR11BA.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vR11CB2 : ∀ k ∈ OneR11CB2.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneR11CB2.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vR11BB3z : ∀ k ∈ OneR11BB3z.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneR11BB3z.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vR11BB4za : ∀ k ∈ (allS false OneR11BB4za.K OneR11BB4za.L PK1), Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := runF_part_skip SetBB4z.rect (T := OneR11BB4za.T) rfl OneR11BB4za.h1 OneR11BB4za.h2 OneR11BB4za.h3 eqY eqO eqS (Slice.le_ok (by native_decide)) (by native_decide)
theorem vR11BB3 : ∀ k ∈ (allS true OneR11BB3.K OneR11BB3.L PK1), Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := runF_part_skip SetBB3.rect (T := OneR11BB3.T) rfl OneR11BB3.h1 OneR11BB3.h2 OneR11BB3.h3 eqY eqO eqS (Slice.le_ok (by native_decide)) (by native_decide)
theorem vR11CB3y_l2 : ∀ k ∈ OneR11CB3y_l2.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneR11CB3y_l2.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vR11BB4zb_l2 : ∀ k ∈ OneR11BB4zb_l2.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneR11BB4zb_l2.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
def KP9 : List (RK × Bool × Bool) := (OneP5DE2.P) ++ (OneP6CA2.P) ++ (OneP6DD4.P) ++ (OneP6DD2.P) ++ (OneP7_3.P) ++ (OneP7_19.P) ++ (OneP7_0.P) ++ (OneP7_10.P) ++ (OneP7_16.P) ++ (OneR11BA.P) ++ (OneR11CB2.P) ++ (OneR11BB3z.P) ++ (allS false OneR11BB4za.K OneR11BB4za.L PK1) ++ (allS true OneR11BB3.K OneR11BB3.L PK1) ++ (OneR11CB3y_l2.P) ++ (OneR11BB4zb_l2.P)
theorem pKP9 : ∀ k ∈ KP9, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := by
  intro k hk; unfold KP9 at hk
  simp only [List.mem_append] at hk
  rcases hk with (((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact vP5DE2 k h
  · exact vP6CA2 k h
  · exact vP6DD4 k h
  · exact vP6DD2 k h
  · exact vP7_3 k h
  · exact vP7_19 k h
  · exact vP7_0 k h
  · exact vP7_10 k h
  · exact vP7_16 k h
  · exact vR11BA k h
  · exact vR11CB2 k h
  · exact vR11BB3z k h
  · exact vR11BB4za k h
  · exact vR11BB3 k h
  · exact vR11CB3y_l2 k h
  · exact vR11BB4zb_l2 k h
end SigmaFifteen.Sto
