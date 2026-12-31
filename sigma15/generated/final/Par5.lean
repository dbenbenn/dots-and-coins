import StoreEq
import Skip
import OneP4BA1
import OneP4CB3y
import OneP4BB3x
import OneP4BB1
import OneP4BB4
import OneP4BB3
import OneP4BB1x
import OneP4BA2
import OneP4BB4y
import OneP5CB4
import OneQ5CB4
import OneQ5BB3
import OneP5BB3
import OneQ5BB3x
import OneP5CB2
import OneP5CC2
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option autoImplicit false
namespace SigmaFifteen.Sto
open Data
theorem vP4BA1 : ∀ k ∈ OneP4BA1.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP4BA1.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP4CB3y : ∀ k ∈ OneP4CB3y.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP4CB3y.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP4BB3x : ∀ k ∈ OneP4BB3x.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP4BB3x.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP4BB1 : ∀ k ∈ OneP4BB1.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP4BB1.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP4BB4 : ∀ k ∈ OneP4BB4.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP4BB4.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP4BB3 : ∀ k ∈ OneP4BB3.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP4BB3.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP4BB1x : ∀ k ∈ OneP4BB1x.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP4BB1x.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP4BA2 : ∀ k ∈ OneP4BA2.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP4BA2.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP4BB4y : ∀ k ∈ (allS false OneP4BB4y.K OneP4BB4y.L PK1), Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := runF_part_skip SetBB4y.rect (T := OneP4BB4y.T) rfl OneP4BB4y.h1 OneP4BB4y.h2 OneP4BB4y.h3 eqY eqO eqS (Slice.le_ok (by native_decide)) (by native_decide)
theorem vP5CB4 : ∀ k ∈ OneP5CB4.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP5CB4.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vQ5CB4 : ∀ k ∈ OneQ5CB4.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneQ5CB4.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vQ5BB3 : ∀ k ∈ OneQ5BB3.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneQ5BB3.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP5BB3 : ∀ k ∈ OneP5BB3.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP5BB3.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vQ5BB3x : ∀ k ∈ OneQ5BB3x.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneQ5BB3x.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP5CB2 : ∀ k ∈ OneP5CB2.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP5CB2.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP5CC2 : ∀ k ∈ OneP5CC2.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP5CC2.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
def KP5 : List (RK × Bool × Bool) := (OneP4BA1.P) ++ (OneP4CB3y.P) ++ (OneP4BB3x.P) ++ (OneP4BB1.P) ++ (OneP4BB4.P) ++ (OneP4BB3.P) ++ (OneP4BB1x.P) ++ (OneP4BA2.P) ++ (allS false OneP4BB4y.K OneP4BB4y.L PK1) ++ (OneP5CB4.P) ++ (OneQ5CB4.P) ++ (OneQ5BB3.P) ++ (OneP5BB3.P) ++ (OneQ5BB3x.P) ++ (OneP5CB2.P) ++ (OneP5CC2.P)
theorem pKP5 : ∀ k ∈ KP5, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := by
  intro k hk; unfold KP5 at hk
  simp only [List.mem_append] at hk
  rcases hk with (((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact vP4BA1 k h
  · exact vP4CB3y k h
  · exact vP4BB3x k h
  · exact vP4BB1 k h
  · exact vP4BB4 k h
  · exact vP4BB3 k h
  · exact vP4BB1x k h
  · exact vP4BA2 k h
  · exact vP4BB4y k h
  · exact vP5CB4 k h
  · exact vQ5CB4 k h
  · exact vQ5BB3 k h
  · exact vP5BB3 k h
  · exact vQ5BB3x k h
  · exact vP5CB2 k h
  · exact vP5CC2 k h
end SigmaFifteen.Sto
