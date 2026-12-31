import Solutions.Sigma15.NumConst
import Solutions.Sigma15.Ex.H8_1_2_2
/-! # `Facts.const` for the quadratics of the tables -/
set_option autoImplicit false
namespace SigmaFifteen.Num
open SigmaFourteen SigmaFifteen SigmaFifteen.One
def c15 (l : ℕ) : ℤ := (qI.getD l #[]).getD 0 0
theorem bd15 : H8_1_2_2.g.bd = b15 := by funext l; simp [GridD.bd, b15, H8_1_2_2.g]
theorem Z15 : constZ H8_1_2_2.g c15 = 30895911317851216 := by decide +kernel
theorem q15_c0 : ∀ l < 12, ((q15 l).c0 : ℝ) = c15 l / 2 ^ 21 := by
  intro l hl
  interval_cases l <;> norm_num [q15, qI, c15]
/-- **`Facts.const`** -/
theorem const15 : 10000 * √3 * (2 * ((15 : ℕ) - 1) / (15 : ℕ) - Cterm 12 b15 q15) ≤ (-692.187 : ℝ) := by
  have h := const_ge H8_1_2_2.vol (q := q15) (c := c15) q15_c0
  rw [bd15, Z15] at h
  have h3 : √3 ≤ 1.7320508076 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hp := Real.pi_gt_d20
  change _ ≤ 10000 * √3 * Cterm 12 b15 q15 at h
  push_cast at h ⊢
  linarith
end SigmaFifteen.Num
#print axioms SigmaFifteen.Num.const15
