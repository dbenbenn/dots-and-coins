import Solutions.Sigma15.Sto4
import Solutions.Sigma15.StoR
/-! # The stored pair table: what `Tab.OK` needs -/
set_option autoImplicit false
namespace SigmaFifteen.Sto
open Tri Tri.K
namespace Raw
variable (R : Raw)
theorem mxb_ge (r e : ℕ) : ∀ (f i z : ℕ), e ≤ i + f → z ≤ R.mxb r e f i z ∧ ∀ j, i ≤ j → j < e → R.bin r j ≤ R.mxb r e f i z
  | 0, i, z, h => ⟨le_rfl, fun j h1 h2 => by omega⟩
  | f + 1, i, z, h => by
    unfold mxb
    split_ifs with h1 h2
    · exact ⟨le_rfl, fun j h3 h4 => by omega⟩
    · obtain ⟨a, b⟩ := mxb_ge r e f (i + 16) (max z (R.blk r (i / 16))) (by omega)
      refine ⟨(le_max_left _ _).trans a, fun j h3 h4 => ?_⟩
      by_cases k : j < i + 16
      · refine le_trans ?_ ((le_max_right _ _).trans a)
        unfold bin
        rw [show j / 16 = i / 16 by omega]
        exact min_le_right _ _
      · exact b j (by omega) h4
    · obtain ⟨a, b⟩ := mxb_ge r e f (i + 1) (max z (R.bin r i)) (by omega)
      refine ⟨(le_max_left _ _).trans a, fun j h3 h4 => ?_⟩
      rcases eq_or_lt_of_le h3 with rfl | k
      · exact (le_max_right _ _).trans a
      · exact b j k h4
/-- the store is a table as soon as the nodes increase -/
theorem tab_ok (h : Inc R.Y) : R.tab.OK := by
  refine ⟨h, fun c c' => le_max_left _ _, fun c c' a b t0 t t1 h0 h1 _ => ?_⟩
  have l0 : t0 / R.w ≤ t / R.w := Nat.div_le_div_right h0
  have l1 : t / R.w ≤ (t1 - 1) / R.w := Nat.div_le_div_right (by omega)
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ((R.mxb_ge _ ((t1 - 1) / R.w + 1) _ _ 0 (by omega)).2 (t / R.w) l0 (by omega))) _
end Raw
end SigmaFifteen.Sto
#print axioms SigmaFifteen.Sto.Raw.tab_ok
