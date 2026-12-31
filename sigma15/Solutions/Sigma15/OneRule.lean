import Solutions.Sigma15.OneRun
/-! # The quadratics of the rule with the integers of the tables -/
set_option autoImplicit false
namespace SigmaFifteen.One
open SigmaFifteen SigmaFifteen.OneArc
/-- twice the coefficients `c0, cM, cN, cMM, cMN, cNN`, times `2^20` -/
def qI : Array (Array Int) := #[#[2096774, -2246580, 2247096, 149772, -136502, -13442], #[2086700, -2235806, 2244471, 149054, -131722, -19065], #[1811272, -1940687, 2107429, 129379, -105062, -48137], #[0, 0, 1115720, 0, 0, -147858], #[0, 0, 943718, 0, 0, -104858], #[0, 0, 943718, 0, 0, -104858], #[0, 0, 768955, 0, 0, -69905], #[0, 0, 768955, 0, 0, -69905], #[-16, 0, 669664, 0, 0, -53356], #[-6, 0, 649118, 0, 0, -49932], #[-8, 0, 561737, 0, 0, -37449], #[-8, 0, 561737, 0, 0, -37449]]
/-- **the quadratics** -/
def q15 (l : ℕ) : Quad := let c := fun i => ((qI.getD l #[]).getD i 0 : ℚ) / 2097152; ⟨c 0, c 1, c 2, c 3, c 4, c 5⟩
/-- the bands -/
noncomputable def b15 (l : ℕ) : ℝ := 1 + l / 36
/-- `2^20 K` of a band: `DD`, `DN`, `NN` -/
def kI : Array (Array Int) := #[#[149772, 81521, -172], #[149054, 83193, -1733], #[129379, 76848, -23820], #[0, 0, -147858], #[0, 0, -104858], #[0, 0, -104858], #[0, 0, -69905], #[0, 0, -69905], #[0, 0, -53356], #[0, 0, -49932], #[0, 0, -37449], #[0, 0, -37449]]
theorem q15_valid : ∀ l < 12, (q15 l).Valid 15 := by decide +kernel
theorem q15_K : ∀ l < 12, ∀ i j, (q15 l).K i j = ((kI.getD l #[]).getD (i.1 + j.1) 0 : ℤ) / (1048576 : ℕ) := by
  intro l hl i j
  interval_cases l <;> fin_cases i <;> fin_cases j <;> norm_num [q15, qI, kI, Quad.K]
theorem q15_rule : Rule b15 q15 := by
  refine ⟨fun _ => rfl, fun l hl => ?_, fun l hl => ?_⟩
  · interval_cases l <;> norm_num [q15, qI, Quad.aN, dU, cU]
  · interval_cases l <;> norm_num [q15, qI, Quad.aM, dA, cA]
theorem b15_start : 1 ≤ b15 0 := by simp [b15]
theorem b15_mono : Monotone b15 := fun i j h => by
  have : (i : ℝ) ≤ j := by exact_mod_cast h
  unfold b15; linarith
/-- **`Facts.one`** for the bands and quadratics of the tables, from runs that join from 0 to 56 -/
theorem q15_one {l : List Run} (h : joined l 0 1879048193 = true) (H : ∀ R ∈ l, R.OK 12 b15 q15) {κ : ℝ} (hκ : 0 < κ) :
    ∀ r : ℝ, 0 < r → r ≤ 4 * (((15 : ℕ) : ℝ) - 1) → -(κ * Sterm 12 b15 q15 r) ≤ κ * runs l r := one_of_runs h H hκ
end SigmaFifteen.One
#print axioms SigmaFifteen.One.q15_rule
#print axioms SigmaFifteen.One.cell_sound
