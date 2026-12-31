import StoreEq
import Skip
import OneP5DC3
import OneP5DC2
import OneP5DD3
import OneP5BB4z
import OneP4BB4x
import OneQ5BB4x
import OneP5CA2
import OneP5DE3
import OneQ5DC3
import OneP6DC3
import OneP6DC2
import OneP6DD3
import OneP6DE3
import OneQ6DC3
import OneP6DE2
import OneP7_12
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option autoImplicit false
namespace SigmaFifteen.Sto
open Data
theorem vP5DC3 : ∀ k ∈ (allS false OneP5DC3.K OneP5DC3.L PK1), Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := runF_part_skip SetDC3.rect (T := OneP5DC3.T) rfl OneP5DC3.h1 OneP5DC3.h2 OneP5DC3.h3 eqY eqO eqS (Slice.le_ok (by native_decide)) (by native_decide)
theorem vP5DC2 : ∀ k ∈ OneP5DC2.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP5DC2.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP5DD3 : ∀ k ∈ (allS true OneP5DD3.K OneP5DD3.L PK1), Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := runF_part_skip SetDD3.rect (T := OneP5DD3.T) rfl OneP5DD3.h1 OneP5DD3.h2 OneP5DD3.h3 eqY eqO eqS (Slice.le_ok (by native_decide)) (by native_decide)
theorem vP5BB4z : ∀ k ∈ OneP5BB4z.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP5BB4z.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP4BB4x : ∀ k ∈ (allS true OneP4BB4x.K OneP4BB4x.L PK1), Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := runF_part_skip SetBB4x.rect (T := OneP4BB4x.T) rfl OneP4BB4x.h1 OneP4BB4x.h2 OneP4BB4x.h3 eqY eqO eqS (Slice.le_ok (by native_decide)) (by native_decide)
theorem vQ5BB4x : ∀ k ∈ OneQ5BB4x.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneQ5BB4x.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP5CA2 : ∀ k ∈ OneP5CA2.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP5CA2.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP5DE3 : ∀ k ∈ OneP5DE3.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP5DE3.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vQ5DC3 : ∀ k ∈ (allS false OneQ5DC3.K OneQ5DC3.L PK2), Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := runF_part_skip SetDC5.rect (T := OneQ5DC3.T) rfl OneQ5DC3.h1 OneQ5DC3.h2 OneQ5DC3.h3 eqY eqO eqS (Slice.le_ok (by native_decide)) (by native_decide)
theorem vP6DC3 : ∀ k ∈ (allS false OneP6DC3.K OneP6DC3.L PK1), Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := runF_part_skip SetDC3.rect (T := OneP6DC3.T) rfl OneP6DC3.h1 OneP6DC3.h2 OneP6DC3.h3 eqY eqO eqS (Slice.le_ok (by native_decide)) (by native_decide)
theorem vP6DC2 : ∀ k ∈ OneP6DC2.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP6DC2.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP6DD3 : ∀ k ∈ OneP6DD3.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP6DD3.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP6DE3 : ∀ k ∈ OneP6DE3.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP6DE3.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vQ6DC3 : ∀ k ∈ (allS false OneQ6DC3.K OneQ6DC3.L PK2), Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := runF_part_skip SetDC5.rect (T := OneQ6DC3.T) rfl OneQ6DC3.h1 OneQ6DC3.h2 OneQ6DC3.h3 eqY eqO eqS (Slice.le_ok (by native_decide)) (by native_decide)
theorem vP6DE2 : ∀ k ∈ OneP6DE2.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP6DE2.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP7_12 : ∀ k ∈ OneP7_12.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP7_12.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
def KP7 : List (RK × Bool × Bool) := (allS false OneP5DC3.K OneP5DC3.L PK1) ++ (OneP5DC2.P) ++ (allS true OneP5DD3.K OneP5DD3.L PK1) ++ (OneP5BB4z.P) ++ (allS true OneP4BB4x.K OneP4BB4x.L PK1) ++ (OneQ5BB4x.P) ++ (OneP5CA2.P) ++ (OneP5DE3.P) ++ (allS false OneQ5DC3.K OneQ5DC3.L PK2) ++ (allS false OneP6DC3.K OneP6DC3.L PK1) ++ (OneP6DC2.P) ++ (OneP6DD3.P) ++ (OneP6DE3.P) ++ (allS false OneQ6DC3.K OneQ6DC3.L PK2) ++ (OneP6DE2.P) ++ (OneP7_12.P)
theorem pKP7 : ∀ k ∈ KP7, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := by
  intro k hk; unfold KP7 at hk
  simp only [List.mem_append] at hk
  rcases hk with (((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact vP5DC3 k h
  · exact vP5DC2 k h
  · exact vP5DD3 k h
  · exact vP5BB4z k h
  · exact vP4BB4x k h
  · exact vQ5BB4x k h
  · exact vP5CA2 k h
  · exact vP5DE3 k h
  · exact vQ5DC3 k h
  · exact vP6DC3 k h
  · exact vP6DC2 k h
  · exact vP6DD3 k h
  · exact vP6DE3 k h
  · exact vQ6DC3 k h
  · exact vP6DE2 k h
  · exact vP7_12 k h
end SigmaFifteen.Sto
