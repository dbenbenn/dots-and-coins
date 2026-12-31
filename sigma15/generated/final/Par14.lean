import StoreEq
import Skip
import OneR22DDb_l2
import OneR22DE_l2
import OneR22DDb
import OneR23DC_l2
import OneR23DC
import OneR24CB
import OneR24CB_l2
import OneR24CB_l3
import OneR24BB
import OneR25BC
import OneR25BB
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option autoImplicit false
namespace SigmaFifteen.Sto
open Data
theorem vR22DDb_l2 : ∀ k ∈ OneR22DDb_l2.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneR22DDb_l2.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vR22DE_l2 : ∀ k ∈ OneR22DE_l2.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneR22DE_l2.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vR22DDb : ∀ k ∈ OneR22DDb.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneR22DDb.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vR23DC_l2 : ∀ k ∈ OneR23DC_l2.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneR23DC_l2.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vR23DC : ∀ k ∈ OneR23DC.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneR23DC.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vR24CB : ∀ k ∈ OneR24CB.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneR24CB.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vR24CB_l2 : ∀ k ∈ OneR24CB_l2.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneR24CB_l2.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vR24CB_l3 : ∀ k ∈ OneR24CB_l3.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneR24CB_l3.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vR24BB : ∀ k ∈ OneR24BB.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneR24BB.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vR25BC : ∀ k ∈ OneR25BC.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneR25BC.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem vR25BB : ∀ k ∈ OneR25BB.P, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := OneR25BB.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
def KP14 : List (RK × Bool × Bool) := (OneR22DDb_l2.P) ++ (OneR22DE_l2.P) ++ (OneR22DDb.P) ++ (OneR23DC_l2.P) ++ (OneR23DC.P) ++ (OneR24CB.P) ++ (OneR24CB_l2.P) ++ (OneR24CB_l3.P) ++ (OneR24BB.P) ++ (OneR25BC.P) ++ (OneR25BB.P)
theorem pKP14 : ∀ k ∈ KP14, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 := by
  intro k hk; unfold KP14 at hk
  simp only [List.mem_append] at hk
  rcases hk with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact vR22DDb_l2 k h
  · exact vR22DE_l2 k h
  · exact vR22DDb k h
  · exact vR23DC_l2 k h
  · exact vR23DC k h
  · exact vR24CB k h
  · exact vR24CB_l2 k h
  · exact vR24CB_l3 k h
  · exact vR24BB k h
  · exact vR25BC k h
  · exact vR25BB k h
end SigmaFifteen.Sto
