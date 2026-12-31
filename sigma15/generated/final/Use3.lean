import StoreEq
import OneP5CC2
import OneQ5CB3
import OneP5CC4
import OneP5BA2x
import OneP5BB3x
import OneP5BA1
import OneQ5BB4
import OneP5BB3y
import OneP5BB3z
import OneP5BB4
import OneP5BA3x
import OneP4BB3y
import OneP4BA2x
import OneP4DE2
import OneP5DC2
import OneP5BB4z
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option autoImplicit false
namespace SigmaFifteen.Sto
open Data
theorem uP5CC2 : (∀ c ∈ OneP5CC2.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ OneP5CC2.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (OneP5CC2.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := OneP5CC2.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem uQ5CB3 : (∀ c ∈ OneQ5CB3.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ OneQ5CB3.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (OneQ5CB3.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := OneQ5CB3.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem uP5CC4 : (∀ c ∈ OneP5CC4.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ OneP5CC4.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (OneP5CC4.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := OneP5CC4.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem uP5BA2x : (∀ c ∈ OneP5BA2x.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ OneP5BA2x.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (OneP5BA2x.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := OneP5BA2x.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem uP5BB3x : (∀ c ∈ OneP5BB3x.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ OneP5BB3x.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (OneP5BB3x.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := OneP5BB3x.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem uP5BA1 : (∀ c ∈ OneP5BA1.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ OneP5BA1.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (OneP5BA1.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := OneP5BA1.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem uQ5BB4 : (∀ c ∈ OneQ5BB4.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ OneQ5BB4.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (OneQ5BB4.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := OneQ5BB4.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem uP5BB3y : (∀ c ∈ OneP5BB3y.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ OneP5BB3y.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (OneP5BB3y.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := OneP5BB3y.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem uP5BB3z : (∀ c ∈ OneP5BB3z.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ OneP5BB3z.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (OneP5BB3z.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := OneP5BB3z.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem uP5BB4 : (∀ c ∈ OneP5BB4.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ OneP5BB4.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (OneP5BB4.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := OneP5BB4.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem uP5BA3x : (∀ c ∈ OneP5BA3x.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ OneP5BA3x.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (OneP5BA3x.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := OneP5BA3x.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem uP4BB3y : (∀ c ∈ OneP4BB3y.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ OneP4BB3y.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (OneP4BB3y.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := OneP4BB3y.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem uP4BA2x : (∀ c ∈ OneP4BA2x.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ OneP4BA2x.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (OneP4BA2x.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := OneP4BA2x.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem uP4DE2 : (∀ c ∈ OneP4DE2.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ OneP4DE2.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (OneP4DE2.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := OneP4DE2.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem uP5DC2 : (∀ c ∈ OneP5DC2.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ OneP5DC2.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (OneP5DC2.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := OneP5DC2.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem uP5BB4z : (∀ c ∈ OneP5BB4z.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ OneP5BB4z.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (OneP5BB4z.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := OneP5BB4z.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
def C3 : List (ℕ × ℕ) := OneP5CC2.C ++ OneQ5CB3.C ++ OneP5CC4.C ++ OneP5BA2x.C ++ OneP5BB3x.C ++ OneP5BA1.C ++ OneQ5BB4.C ++ OneP5BB3y.C ++ OneP5BB3z.C ++ OneP5BB4.C ++ OneP5BA3x.C ++ OneP4BB3y.C ++ OneP4BA2x.C ++ OneP4DE2.C ++ OneP5DC2.C ++ OneP5BB4z.C
def S3 : List ℕ := OneP5CC2.S ++ OneQ5CB3.S ++ OneP5CC4.S ++ OneP5BA2x.S ++ OneP5BB3x.S ++ OneP5BA1.S ++ OneQ5BB4.S ++ OneP5BB3y.S ++ OneP5BB3z.S ++ OneP5BB4.S ++ OneP5BA3x.S ++ OneP4BB3y.S ++ OneP4BA2x.S ++ OneP4DE2.S ++ OneP5DC2.S ++ OneP5BB4z.S
theorem c3 : ∀ c ∈ C3, Cell 12 One.b15 One.q15 raw.tab c.1 c.2 := by
  intro c hc; unfold C3 at hc
  simp only [List.mem_append] at hc
  rcases hc with (((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact uP5CC2.1 c h
  · exact uQ5CB3.1 c h
  · exact uP5CC4.1 c h
  · exact uP5BA2x.1 c h
  · exact uP5BB3x.1 c h
  · exact uP5BA1.1 c h
  · exact uQ5BB4.1 c h
  · exact uP5BB3y.1 c h
  · exact uP5BB3z.1 c h
  · exact uP5BB4.1 c h
  · exact uP5BA3x.1 c h
  · exact uP4BB3y.1 c h
  · exact uP4BA2x.1 c h
  · exact uP4DE2.1 c h
  · exact uP5DC2.1 c h
  · exact uP5BB4z.1 c h
theorem s3 : ∀ c ∈ S3, Strip 12 One.b15 One.q15 raw.tab c := by
  intro c hc; unfold S3 at hc
  simp only [List.mem_append] at hc
  rcases hc with (((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact uP5CC2.2.1 c h
  · exact uQ5CB3.2.1 c h
  · exact uP5CC4.2.1 c h
  · exact uP5BA2x.2.1 c h
  · exact uP5BB3x.2.1 c h
  · exact uP5BA1.2.1 c h
  · exact uQ5BB4.2.1 c h
  · exact uP5BB3y.2.1 c h
  · exact uP5BB3z.2.1 c h
  · exact uP5BB4.2.1 c h
  · exact uP5BA3x.2.1 c h
  · exact uP4BB3y.2.1 c h
  · exact uP4BA2x.2.1 c h
  · exact uP4DE2.2.1 c h
  · exact uP5DC2.2.1 c h
  · exact uP5BB4z.2.1 c h
end SigmaFifteen.Sto
#print axioms SigmaFifteen.Sto.c3
