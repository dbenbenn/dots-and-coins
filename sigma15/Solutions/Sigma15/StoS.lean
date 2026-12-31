import Solutions.Sigma15.StoI
import Solutions.Sigma15.TriK6
import Solutions.Sigma15.OneRule
/-! # The runs of S in files: one theorem for every run of a list -/
set_option autoImplicit false
namespace SigmaFifteen.Sto
open Tri.K One OneArc
instance : Inhabited Rn := ⟨⟨0, 0, #[]⟩⟩
/-- the check of a run: tolerances `N`, `L`, `M` in units of `10^12`, tried in order -/
def runB (R : Rn) (lev s levS levM : ℕ) (τ : List (ℕ × ℕ × ℕ)) : Bool :=
  decide (0 < R.a) && decide (2 ≤ R.s.size) && (mkEnv lev s levS levM).okRun (τ.map fun t => ⟨t.1 * 10 ^ 12, t.2.1 * 10 ^ 12, t.2.2 * 10 ^ 12⟩) R.a R.b R.s
theorem runB_ok {R : Rn} {lev s levS levM : ℕ} {τ : List (ℕ × ℕ × ℕ)} (h1 : lev + 5 ≤ Dm) (h2 : s + levS + 5 ≤ Dm) (h3 : levM ≤ Dm) (h : runB R lev s levS levM τ = true) :
    R.run.OK 12 b15 q15 := by
  unfold runB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact Run.ok (cell_sound h1 h2 h3 q15_rule) _ h.1.1 h.1.2 h.2
/-- all runs of the list from the single ones -/
theorem runs_all {l : List Rn} {P : Rn → Prop} {n : ℕ} (hn : l.length = n) (H : ∀ i < n, P l[i]!) : ∀ r ∈ l, P r := fun r hr => by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hr
  have := H i (hn ▸ hi)
  rwa [getElem!_pos l i hi] at this
end SigmaFifteen.Sto
#print axioms SigmaFifteen.Sto.runB_ok
