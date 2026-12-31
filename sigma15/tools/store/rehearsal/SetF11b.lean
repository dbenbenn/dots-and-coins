import Solutions.Sigma15.Ex.QRule
import Solutions.Sigma15.StoH
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 200000
set_option autoImplicit false
namespace SigmaFifteen.Sto.SetF11b
open SigmaFourteen Num Pr Sx
def g : GridD := H8_1_1_4.g
def L : List (BinC × Bool) := H8_1_1_4.Bs.map (·, false)
def ZR : Setup × List Src := mkSetup 11 1024 5698205888 (g.L * g.ns) g.A g.ns g.V0 g.V1 FS.Kn (keysB (toB L)) false
def Z : Setup := ZR.1
def E : Env := ⟨tabV, g.L * g.ns, g.A, g.ns, g.V1, FS.Kn, 4, toB L, toB L, ZR.2, ZR.2⟩
def o : ℕ := 2 ^ 60
theorem hL : ∀ b ∈ L, b.1.chk tabV g = true := fun b hb => by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
  exact H8_1_1_4.hBs a ha
theorem hZ : Z.ok (g.L * g.ns) g.A g.ns g.V0 g.V1 FS.Kn = true := by native_decide
theorem hV : ∀ k ∈ keysB E.B, k.1 ∈ g.I ∧ 1 ≤ g.V0 k.1 := by native_decide
theorem file {Q : Tab} {XS YS : List Side} {J C : List (ℕ × ℕ)} {S : List ℕ} (h : fileB Q Z E o 1048576 XS YS J C S = true) :
    (∀ c ∈ C, Cell 12 One.b15 One.q15 Q c.1 c.2) ∧ ∀ c ∈ S, Strip 12 One.b15 One.q15 Q c := by
  have := file_ok H8_1_1_4.vol ruleF hZ (E := E) ⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩ tabV_ok hL hL rfl rfl hV hV h
  have e : H8_1_1_4.g.bd = One.b15 := by funext l; simp [GridD.bd, One.b15, H8_1_1_4.g]
  rwa [e] at this
end SigmaFifteen.Sto.SetF11b
