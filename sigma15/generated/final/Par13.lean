import StoreEq
import Skip
import OneR21DC
import OneR21CB
import OneR21BB
import OneR21DC_l2
import OneR21BB4_l2
import OneR21CA
import OneR21DE
import OneR21DD
import OneR22BBy_l3
import OneR22DC_l2
import OneR22BB_l2
import OneR22BBy_l2
import OneR22DD
import OneR22CC_l2
import OneR22CB_l2
import OneR22DD_l2
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option autoImplicit false
namespace SigmaFifteen.Sto
open Data
theorem vR21DC : ∀ k ∈ OneR21DC.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneR21DC.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vR21CB : ∀ k ∈ (allS true OneR21CB.K OneR21CB.L PK1), Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := runF_part_skip SetCB4y.rect (T := OneR21CB.T) rfl OneR21CB.h1 OneR21CB.h2 OneR21CB.h3 eqY eqO eqS (Slice.le_ok (by native_decide)) (by native_decide)
theorem vR21BB : ∀ k ∈ OneR21BB.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneR21BB.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vR21DC_l2 : ∀ k ∈ OneR21DC_l2.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneR21DC_l2.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vR21BB4_l2 : ∀ k ∈ OneR21BB4_l2.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneR21BB4_l2.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vR21CA : ∀ k ∈ OneR21CA.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneR21CA.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vR21DE : ∀ k ∈ OneR21DE.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneR21DE.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vR21DD : ∀ k ∈ OneR21DD.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneR21DD.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vR22BBy_l3 : ∀ k ∈ OneR22BBy_l3.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneR22BBy_l3.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vR22DC_l2 : ∀ k ∈ OneR22DC_l2.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneR22DC_l2.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vR22BB_l2 : ∀ k ∈ OneR22BB_l2.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneR22BB_l2.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vR22BBy_l2 : ∀ k ∈ OneR22BBy_l2.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneR22BBy_l2.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vR22DD : ∀ k ∈ OneR22DD.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneR22DD.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vR22CC_l2 : ∀ k ∈ OneR22CC_l2.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneR22CC_l2.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vR22CB_l2 : ∀ k ∈ (allS true OneR22CB_l2.K OneR22CB_l2.L PK2), Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := runF_part_skip SetCB4y.rect (T := OneR22CB_l2.T) rfl OneR22CB_l2.h1 OneR22CB_l2.h2 OneR22CB_l2.h3 eqY eqO eqS (Slice.le_ok (by native_decide)) (by native_decide)
theorem vR22DD_l2 : ∀ k ∈ OneR22DD_l2.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneR22DD_l2.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
def KP13 : List (RK × Bool × Bool) := (OneR21DC.P) ++ (allS true OneR21CB.K OneR21CB.L PK1) ++ (OneR21BB.P) ++ (OneR21DC_l2.P) ++ (OneR21BB4_l2.P) ++ (OneR21CA.P) ++ (OneR21DE.P) ++ (OneR21DD.P) ++ (OneR22BBy_l3.P) ++ (OneR22DC_l2.P) ++ (OneR22BB_l2.P) ++ (OneR22BBy_l2.P) ++ (OneR22DD.P) ++ (OneR22CC_l2.P) ++ (allS true OneR22CB_l2.K OneR22CB_l2.L PK2) ++ (OneR22DD_l2.P)
theorem pKP13 : ∀ k ∈ KP13, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := by
  intro k hk; unfold KP13 at hk
  simp only [List.mem_append] at hk
  rcases hk with (((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact vR21DC k h
  · exact vR21CB k h
  · exact vR21BB k h
  · exact vR21DC_l2 k h
  · exact vR21BB4_l2 k h
  · exact vR21CA k h
  · exact vR21DE k h
  · exact vR21DD k h
  · exact vR22BBy_l3 k h
  · exact vR22DC_l2 k h
  · exact vR22BB_l2 k h
  · exact vR22BBy_l2 k h
  · exact vR22DD k h
  · exact vR22CC_l2 k h
  · exact vR22CB_l2 k h
  · exact vR22DD_l2 k h
end SigmaFifteen.Sto
