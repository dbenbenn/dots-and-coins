import StoreEq
import Skip
import OneP7_2
import OneP7_11
import OneP7_21
import OneP7_9
import OneP7_15
import OneP7_17
import OneP7_7
import OneP7_18
import OneP7_4
import OneP7_13
import OneP7_14
import OneP7_20
import OneP7_22
import OneP7_6
import OneP7_8
import OneP8_0
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option autoImplicit false
namespace SigmaFifteen.Sto
open Data
theorem vP7_2 : ∀ k ∈ (allS false OneP7_2.K OneP7_2.L PK1), Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := runF_part_skip SetCB5y.rect (T := OneP7_2.T) rfl OneP7_2.h1 OneP7_2.h2 OneP7_2.h3 eqY eqO eqS (Slice.le_ok (by native_decide)) (by native_decide)
theorem vP7_11 : ∀ k ∈ OneP7_11.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP7_11.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP7_21 : ∀ k ∈ OneP7_21.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP7_21.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP7_9 : ∀ k ∈ OneP7_9.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP7_9.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP7_15 : ∀ k ∈ OneP7_15.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP7_15.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP7_17 : ∀ k ∈ OneP7_17.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP7_17.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP7_7 : ∀ k ∈ (allS false OneP7_7.K OneP7_7.L PK2), Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := runF_part_skip SetBB4y.rect (T := OneP7_7.T) rfl OneP7_7.h1 OneP7_7.h2 OneP7_7.h3 eqY eqO eqS (Slice.le_ok (by native_decide)) (by native_decide)
theorem vP7_18 : ∀ k ∈ OneP7_18.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP7_18.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP7_4 : ∀ k ∈ OneP7_4.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP7_4.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP7_13 : ∀ k ∈ OneP7_13.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP7_13.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP7_14 : ∀ k ∈ OneP7_14.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP7_14.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP7_20 : ∀ k ∈ OneP7_20.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP7_20.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP7_22 : ∀ k ∈ OneP7_22.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP7_22.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP7_6 : ∀ k ∈ (allS false OneP7_6.K OneP7_6.L PK2), Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := runF_part_skip SetDC5.rect (T := OneP7_6.T) rfl OneP7_6.h1 OneP7_6.h2 OneP7_6.h3 eqY eqO eqS (Slice.le_ok (by native_decide)) (by native_decide)
theorem vP7_8 : ∀ k ∈ OneP7_8.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP7_8.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP8_0 : ∀ k ∈ (allS false OneP8_0.K OneP8_0.L PK2), Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := runF_part_skip SetBB4z.rect (T := OneP8_0.T) rfl OneP8_0.h1 OneP8_0.h2 OneP8_0.h3 eqY eqO eqS (Slice.le_ok (by native_decide)) (by native_decide)
def KP8 : List (RK × Bool × Bool) := (allS false OneP7_2.K OneP7_2.L PK1) ++ (OneP7_11.P) ++ (OneP7_21.P) ++ (OneP7_9.P) ++ (OneP7_15.P) ++ (OneP7_17.P) ++ (allS false OneP7_7.K OneP7_7.L PK2) ++ (OneP7_18.P) ++ (OneP7_4.P) ++ (OneP7_13.P) ++ (OneP7_14.P) ++ (OneP7_20.P) ++ (OneP7_22.P) ++ (allS false OneP7_6.K OneP7_6.L PK2) ++ (OneP7_8.P) ++ (allS false OneP8_0.K OneP8_0.L PK2)
theorem pKP8 : ∀ k ∈ KP8, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := by
  intro k hk; unfold KP8 at hk
  simp only [List.mem_append] at hk
  rcases hk with (((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact vP7_2 k h
  · exact vP7_11 k h
  · exact vP7_21 k h
  · exact vP7_9 k h
  · exact vP7_15 k h
  · exact vP7_17 k h
  · exact vP7_7 k h
  · exact vP7_18 k h
  · exact vP7_4 k h
  · exact vP7_13 k h
  · exact vP7_14 k h
  · exact vP7_20 k h
  · exact vP7_22 k h
  · exact vP7_6 k h
  · exact vP7_8 k h
  · exact vP8_0 k h
end SigmaFifteen.Sto
