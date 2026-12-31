import StoreEq
import Skip
import OneQ5CB3
import OneP5CC4
import OneP5BA2x
import OneP5BB2
import OneP5BB3x
import OneP5BA1
import OneP5BB1y
import OneQ5BB4
import OneP5BB3y
import OneP5BB3z
import OneP5BB4
import OneP5BA3x
import OneP4BB3y
import OneP4BA2x
import OneP4DE2
import OneP4BB4z
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option autoImplicit false
namespace SigmaFifteen.Sto
open Data
theorem vQ5CB3 : ∀ k ∈ OneQ5CB3.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneQ5CB3.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP5CC4 : ∀ k ∈ OneP5CC4.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP5CC4.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP5BA2x : ∀ k ∈ OneP5BA2x.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP5BA2x.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP5BB2 : ∀ k ∈ (allS true OneP5BB2.K OneP5BB2.L PK1), Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := runF_part_skip SetBB3.rect (T := OneP5BB2.T) rfl OneP5BB2.h1 OneP5BB2.h2 OneP5BB2.h3 eqY eqO eqS (Slice.le_ok (by native_decide)) (by native_decide)
theorem vP5BB3x : ∀ k ∈ OneP5BB3x.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP5BB3x.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP5BA1 : ∀ k ∈ OneP5BA1.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP5BA1.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP5BB1y : ∀ k ∈ (allS false OneP5BB1y.K OneP5BB1y.L PK1), Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := runF_part_skip SetBB2y.rect (T := OneP5BB1y.T) rfl OneP5BB1y.h1 OneP5BB1y.h2 OneP5BB1y.h3 eqY eqO eqS (Slice.le_ok (by native_decide)) (by native_decide)
theorem vQ5BB4 : ∀ k ∈ OneQ5BB4.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneQ5BB4.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP5BB3y : ∀ k ∈ OneP5BB3y.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP5BB3y.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP5BB3z : ∀ k ∈ OneP5BB3z.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP5BB3z.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP5BB4 : ∀ k ∈ OneP5BB4.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP5BB4.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP5BA3x : ∀ k ∈ OneP5BA3x.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP5BA3x.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP4BB3y : ∀ k ∈ OneP4BB3y.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP4BB3y.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP4BA2x : ∀ k ∈ OneP4BA2x.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP4BA2x.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP4DE2 : ∀ k ∈ OneP4DE2.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP4DE2.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP4BB4z : ∀ k ∈ (allS true OneP4BB4z.K OneP4BB4z.L PK1), Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := runF_part_skip SetBB4z.rect (T := OneP4BB4z.T) rfl OneP4BB4z.h1 OneP4BB4z.h2 OneP4BB4z.h3 eqY eqO eqS (Slice.le_ok (by native_decide)) (by native_decide)
def KP6 : List (RK × Bool × Bool) := (OneQ5CB3.P) ++ (OneP5CC4.P) ++ (OneP5BA2x.P) ++ (allS true OneP5BB2.K OneP5BB2.L PK1) ++ (OneP5BB3x.P) ++ (OneP5BA1.P) ++ (allS false OneP5BB1y.K OneP5BB1y.L PK1) ++ (OneQ5BB4.P) ++ (OneP5BB3y.P) ++ (OneP5BB3z.P) ++ (OneP5BB4.P) ++ (OneP5BA3x.P) ++ (OneP4BB3y.P) ++ (OneP4BA2x.P) ++ (OneP4DE2.P) ++ (allS true OneP4BB4z.K OneP4BB4z.L PK1)
theorem pKP6 : ∀ k ∈ KP6, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := by
  intro k hk; unfold KP6 at hk
  simp only [List.mem_append] at hk
  rcases hk with (((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact vQ5CB3 k h
  · exact vP5CC4 k h
  · exact vP5BA2x k h
  · exact vP5BB2 k h
  · exact vP5BB3x k h
  · exact vP5BA1 k h
  · exact vP5BB1y k h
  · exact vQ5BB4 k h
  · exact vP5BB3y k h
  · exact vP5BB3z k h
  · exact vP5BB4 k h
  · exact vP5BA3x k h
  · exact vP4BB3y k h
  · exact vP4BA2x k h
  · exact vP4DE2 k h
  · exact vP4BB4z k h
end SigmaFifteen.Sto
