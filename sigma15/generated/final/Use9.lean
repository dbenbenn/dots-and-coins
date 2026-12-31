import StoreEq
import OneR21DE
import OneR21DD
import OneR22BBy_l3
import OneR22DC_l2
import OneR22BB_l2
import OneR22BBy_l2
import OneR22DD
import OneR22CC_l2
import OneR22DD_l2
import OneR22DDb_l2
import OneR22DE_l2
import OneR22DDb
import OneR23DC_l2
import OneR23DC
import OneR24CB
import OneR24CB_l2
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option autoImplicit false
namespace SigmaFifteen.Sto
open Data
theorem uR21DE : (∀ c ∈ OneR21DE.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ OneR21DE.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (OneR21DE.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := OneR21DE.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem uR21DD : (∀ c ∈ OneR21DD.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ OneR21DD.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (OneR21DD.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := OneR21DD.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem uR22BBy_l3 : (∀ c ∈ OneR22BBy_l3.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ OneR22BBy_l3.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (OneR22BBy_l3.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := OneR22BBy_l3.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem uR22DC_l2 : (∀ c ∈ OneR22DC_l2.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ OneR22DC_l2.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (OneR22DC_l2.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := OneR22DC_l2.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem uR22BB_l2 : (∀ c ∈ OneR22BB_l2.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ OneR22BB_l2.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (OneR22BB_l2.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := OneR22BB_l2.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem uR22BBy_l2 : (∀ c ∈ OneR22BBy_l2.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ OneR22BBy_l2.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (OneR22BBy_l2.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := OneR22BBy_l2.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem uR22DD : (∀ c ∈ OneR22DD.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ OneR22DD.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (OneR22DD.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := OneR22DD.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem uR22CC_l2 : (∀ c ∈ OneR22CC_l2.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ OneR22CC_l2.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (OneR22CC_l2.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := OneR22CC_l2.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem uR22DD_l2 : (∀ c ∈ OneR22DD_l2.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ OneR22DD_l2.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (OneR22DD_l2.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := OneR22DD_l2.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem uR22DDb_l2 : (∀ c ∈ OneR22DDb_l2.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ OneR22DDb_l2.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (OneR22DDb_l2.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := OneR22DDb_l2.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem uR22DE_l2 : (∀ c ∈ OneR22DE_l2.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ OneR22DE_l2.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (OneR22DE_l2.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := OneR22DE_l2.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem uR22DDb : (∀ c ∈ OneR22DDb.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ OneR22DDb.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (OneR22DDb.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := OneR22DDb.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem uR23DC_l2 : (∀ c ∈ OneR23DC_l2.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ OneR23DC_l2.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (OneR23DC_l2.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := OneR23DC_l2.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem uR23DC : (∀ c ∈ OneR23DC.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ OneR23DC.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (OneR23DC.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := OneR23DC.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem uR24CB : (∀ c ∈ OneR24CB.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ OneR24CB.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (OneR24CB.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := OneR24CB.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
theorem uR24CB_l2 : (∀ c ∈ OneR24CB_l2.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ OneR24CB_l2.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (OneR24CB_l2.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := OneR24CB_l2.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)
def C9 : List (ℕ × ℕ) := OneR21DE.C ++ OneR21DD.C ++ OneR22BBy_l3.C ++ OneR22DC_l2.C ++ OneR22BB_l2.C ++ OneR22BBy_l2.C ++ OneR22DD.C ++ OneR22CC_l2.C ++ OneR22DD_l2.C ++ OneR22DDb_l2.C ++ OneR22DE_l2.C ++ OneR22DDb.C ++ OneR23DC_l2.C ++ OneR23DC.C ++ OneR24CB.C ++ OneR24CB_l2.C
def S9 : List ℕ := OneR21DE.S ++ OneR21DD.S ++ OneR22BBy_l3.S ++ OneR22DC_l2.S ++ OneR22BB_l2.S ++ OneR22BBy_l2.S ++ OneR22DD.S ++ OneR22CC_l2.S ++ OneR22DD_l2.S ++ OneR22DDb_l2.S ++ OneR22DE_l2.S ++ OneR22DDb.S ++ OneR23DC_l2.S ++ OneR23DC.S ++ OneR24CB.S ++ OneR24CB_l2.S
theorem c9 : ∀ c ∈ C9, Cell 12 One.b15 One.q15 raw.tab c.1 c.2 := by
  intro c hc; unfold C9 at hc
  simp only [List.mem_append] at hc
  rcases hc with (((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact uR21DE.1 c h
  · exact uR21DD.1 c h
  · exact uR22BBy_l3.1 c h
  · exact uR22DC_l2.1 c h
  · exact uR22BB_l2.1 c h
  · exact uR22BBy_l2.1 c h
  · exact uR22DD.1 c h
  · exact uR22CC_l2.1 c h
  · exact uR22DD_l2.1 c h
  · exact uR22DDb_l2.1 c h
  · exact uR22DE_l2.1 c h
  · exact uR22DDb.1 c h
  · exact uR23DC_l2.1 c h
  · exact uR23DC.1 c h
  · exact uR24CB.1 c h
  · exact uR24CB_l2.1 c h
theorem s9 : ∀ c ∈ S9, Strip 12 One.b15 One.q15 raw.tab c := by
  intro c hc; unfold S9 at hc
  simp only [List.mem_append] at hc
  rcases hc with (((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact uR21DE.2.1 c h
  · exact uR21DD.2.1 c h
  · exact uR22BBy_l3.2.1 c h
  · exact uR22DC_l2.2.1 c h
  · exact uR22BB_l2.2.1 c h
  · exact uR22BBy_l2.2.1 c h
  · exact uR22DD.2.1 c h
  · exact uR22CC_l2.2.1 c h
  · exact uR22DD_l2.2.1 c h
  · exact uR22DDb_l2.2.1 c h
  · exact uR22DE_l2.2.1 c h
  · exact uR22DDb.2.1 c h
  · exact uR23DC_l2.2.1 c h
  · exact uR23DC.2.1 c h
  · exact uR24CB.2.1 c h
  · exact uR24CB_l2.2.1 c h
end SigmaFifteen.Sto
#print axioms SigmaFifteen.Sto.c9
