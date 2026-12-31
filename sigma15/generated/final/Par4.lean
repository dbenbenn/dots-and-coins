import StoreEq
import Skip
import OneP3BA2x
import OneP3DC2
import OneP3CA2
import OneP3BB4
import OneP3BB4x
import OneP3CC2
import OneP3BB3
import OneP3CB2
import OneP3DE2
import OnePDE2a
import OneP4BB2x
import OneP4CC4
import OneP4DC2
import OneP4CB2
import OneP4CB5y
import OneP4CB2y
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option autoImplicit false
namespace SigmaFifteen.Sto
open Data
theorem vP3BA2x : ∀ k ∈ OneP3BA2x.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP3BA2x.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP3DC2 : ∀ k ∈ OneP3DC2.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP3DC2.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP3CA2 : ∀ k ∈ OneP3CA2.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP3CA2.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP3BB4 : ∀ k ∈ OneP3BB4.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP3BB4.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP3BB4x : ∀ k ∈ (allS true OneP3BB4x.K OneP3BB4x.L PK1), Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := runF_part_skip SetBB4x.rect (T := OneP3BB4x.T) rfl OneP3BB4x.h1 OneP3BB4x.h2 OneP3BB4x.h3 eqY eqO eqS (Slice.le_ok (by native_decide)) (by native_decide)
theorem vP3CC2 : ∀ k ∈ OneP3CC2.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP3CC2.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP3BB3 : ∀ k ∈ (allS true OneP3BB3.K OneP3BB3.L PK1), Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := runF_part_skip SetBB4.rect (T := OneP3BB3.T) rfl OneP3BB3.h1 OneP3BB3.h2 OneP3BB3.h3 eqY eqO eqS (Slice.le_ok (by native_decide)) (by native_decide)
theorem vP3CB2 : ∀ k ∈ (allS true OneP3CB2.K OneP3CB2.L PK1), Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := runF_part_skip SetCB3.rect (T := OneP3CB2.T) rfl OneP3CB2.h1 OneP3CB2.h2 OneP3CB2.h3 eqY eqO eqS (Slice.le_ok (by native_decide)) (by native_decide)
theorem vP3DE2 : ∀ k ∈ OneP3DE2.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP3DE2.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vPDE2a : ∀ k ∈ OnePDE2a.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OnePDE2a.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP4BB2x : ∀ k ∈ OneP4BB2x.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP4BB2x.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP4CC4 : ∀ k ∈ OneP4CC4.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP4CC4.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP4DC2 : ∀ k ∈ OneP4DC2.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP4DC2.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP4CB2 : ∀ k ∈ OneP4CB2.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP4CB2.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP4CB5y : ∀ k ∈ OneP4CB5y.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP4CB5y.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vP4CB2y : ∀ k ∈ OneP4CB2y.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneP4CB2y.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
def KP4 : List (RK × Bool × Bool) := (OneP3BA2x.P) ++ (OneP3DC2.P) ++ (OneP3CA2.P) ++ (OneP3BB4.P) ++ (allS true OneP3BB4x.K OneP3BB4x.L PK1) ++ (OneP3CC2.P) ++ (allS true OneP3BB3.K OneP3BB3.L PK1) ++ (allS true OneP3CB2.K OneP3CB2.L PK1) ++ (OneP3DE2.P) ++ (OnePDE2a.P) ++ (OneP4BB2x.P) ++ (OneP4CC4.P) ++ (OneP4DC2.P) ++ (OneP4CB2.P) ++ (OneP4CB5y.P) ++ (OneP4CB2y.P)
theorem pKP4 : ∀ k ∈ KP4, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := by
  intro k hk; unfold KP4 at hk
  simp only [List.mem_append] at hk
  rcases hk with (((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact vP3BA2x k h
  · exact vP3DC2 k h
  · exact vP3CA2 k h
  · exact vP3BB4 k h
  · exact vP3BB4x k h
  · exact vP3CC2 k h
  · exact vP3BB3 k h
  · exact vP3CB2 k h
  · exact vP3DE2 k h
  · exact vPDE2a k h
  · exact vP4BB2x k h
  · exact vP4CC4 k h
  · exact vP4DC2 k h
  · exact vP4CB2 k h
  · exact vP4CB5y k h
  · exact vP4CB2y k h
end SigmaFifteen.Sto
