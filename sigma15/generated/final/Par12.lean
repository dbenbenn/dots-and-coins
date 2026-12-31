import StoreEq
import Skip
import OneR17BB
import OneR17DC_l2
import OneR17DC
import OneR17DCx_l2
import OneR17DE3x_l2
import OneR17DE3
import OneR17DE2a
import OneR17DE2b
import OneR17DD
import OneR19DC
import OneR19DC_l2
import OneR19DD
import OneR19DE
import OneR20DEb_l2
import OneR20DE_l2
import OneR20DC_l2
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option autoImplicit false
namespace SigmaFifteen.Sto
open Data
theorem vR17BB : ∀ k ∈ OneR17BB.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneR17BB.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vR17DC_l2 : ∀ k ∈ OneR17DC_l2.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneR17DC_l2.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vR17DC : ∀ k ∈ (allS false OneR17DC.K OneR17DC.L PK1), Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := runF_part_skip SetDC3.rect (T := OneR17DC.T) rfl OneR17DC.h1 OneR17DC.h2 OneR17DC.h3 eqY eqO eqS (Slice.le_ok (by native_decide)) (by native_decide)
theorem vR17DCx_l2 : ∀ k ∈ OneR17DCx_l2.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneR17DCx_l2.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vR17DE3x_l2 : ∀ k ∈ OneR17DE3x_l2.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneR17DE3x_l2.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vR17DE3 : ∀ k ∈ OneR17DE3.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneR17DE3.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vR17DE2a : ∀ k ∈ OneR17DE2a.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneR17DE2a.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vR17DE2b : ∀ k ∈ OneR17DE2b.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneR17DE2b.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vR17DD : ∀ k ∈ OneR17DD.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneR17DD.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vR19DC : ∀ k ∈ OneR19DC.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneR19DC.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vR19DC_l2 : ∀ k ∈ OneR19DC_l2.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneR19DC_l2.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vR19DD : ∀ k ∈ OneR19DD.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneR19DD.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vR19DE : ∀ k ∈ OneR19DE.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneR19DE.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vR20DEb_l2 : ∀ k ∈ OneR20DEb_l2.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneR20DEb_l2.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vR20DE_l2 : ∀ k ∈ OneR20DE_l2.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneR20DE_l2.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vR20DC_l2 : ∀ k ∈ OneR20DC_l2.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneR20DC_l2.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
def KP12 : List (RK × Bool × Bool) := (OneR17BB.P) ++ (OneR17DC_l2.P) ++ (allS false OneR17DC.K OneR17DC.L PK1) ++ (OneR17DCx_l2.P) ++ (OneR17DE3x_l2.P) ++ (OneR17DE3.P) ++ (OneR17DE2a.P) ++ (OneR17DE2b.P) ++ (OneR17DD.P) ++ (OneR19DC.P) ++ (OneR19DC_l2.P) ++ (OneR19DD.P) ++ (OneR19DE.P) ++ (OneR20DEb_l2.P) ++ (OneR20DE_l2.P) ++ (OneR20DC_l2.P)
theorem pKP12 : ∀ k ∈ KP12, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := by
  intro k hk; unfold KP12 at hk
  simp only [List.mem_append] at hk
  rcases hk with (((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact vR17BB k h
  · exact vR17DC_l2 k h
  · exact vR17DC k h
  · exact vR17DCx_l2 k h
  · exact vR17DE3x_l2 k h
  · exact vR17DE3 k h
  · exact vR17DE2a k h
  · exact vR17DE2b k h
  · exact vR17DD k h
  · exact vR19DC k h
  · exact vR19DC_l2 k h
  · exact vR19DD k h
  · exact vR19DE k h
  · exact vR20DEb_l2 k h
  · exact vR20DE_l2 k h
  · exact vR20DC_l2 k h
end SigmaFifteen.Sto
