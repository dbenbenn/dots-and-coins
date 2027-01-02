import Solutions.Sigma15R.OneFin
import Solutions.Sigma15R.BesM
/-! # The far bounds of one partner: the fields `one1`, `one2`, `one3`, `rem` with the constants of `farC` -/
set_option autoImplicit false
set_option maxHeartbeats 0
namespace SigmaFifteen.Bes
open SigmaFifteen.FarR

/-- blocks of length `w` with step `2^-e` on `[a, b]` -/
def pcs (e a b w : ℕ) : List (ℕ × ℕ × ℕ) := (List.range ((b - a) / w)).map fun i => (e, (a + i * w) * 2 ^ e, w * 2 ^ e)
def planOne : List (ℕ × ℕ × ℕ) := pcs 9 56 68 1 ++ pcs 8 68 100 1 ++ pcs 7 100 200 2 ++ pcs 6 200 1000 10

theorem one_check {u : ℕ} {c0 : ℤ} {l : List (ℕ × ℤ)} {t : ℤ} (h1 : shs l = true) (h2 : (planOne.all fun b => blkO (onOf u c0 l) t b.1 b.2.1 b.2.2) = true) (h3 : tailO (onOf u c0 l) t 0 1000 = true) :
    oneOK u c0 l t planOne 0 1000 := ⟨h1, by decide +kernel, List.all_eq_true.1 h2, h3⟩

theorem sameN : OneB.Sm.lS.map Prod.fst = OneB.Sm.lB.map Prod.fst := by native_decide
theorem far1 : oneOK 8 OneB.Sm.c0S OneB.Sm.lS 452854 planOne 0 1000 := one_check (by native_decide) (by native_decide) (by native_decide)
theorem far2 : oneOK (8 + 1) (2 * OneB.Sm.c0S + 1 * OneB.Sm.c0B) (mix 2 1 OneB.Sm.lS OneB.Sm.lB) 473170 planOne 0 1000 := one_check (by native_decide) (by native_decide) (by native_decide)
theorem far3 : oneOK 8 (1 * OneB.Sm.c0S + 1 * OneB.Sm.c0B) (mix 1 1 OneB.Sm.lS OneB.Sm.lB) 493487 planOne 0 1000 := one_check (by native_decide) (by native_decide) (by native_decide)
theorem far4 : oneOK 8 OneB.Sm.c0B OneB.Sm.lB 50463 planOne 0 1000 := one_check (by native_decide) (by native_decide) (by native_decide)

/-- **`FarBounds` with `t1 = 6.91`, `t2 = 7.22`, `t3 = 7.53`, `B = .77`** (rounded up to `2^-16`) for any cells, from the fields `pair` and `two` -/
theorem far_of_pairs {E J : List (ℕ × ℕ × ℤ)}
    (pair : ∀ c ∈ E, ∀ z : ℝ, InCell c z → ∀ r θ : ℝ, 56 < r → s3 r + v3 r z θ ≤ c.2.2 / 2 ^ 16)
    (two : ∀ c ∈ J, ∀ z : ℝ, InCell c z → ∀ x y : ℝ, 56 < y → y ≤ x → x ≤ y + z →
      s3 x + s3 y + v3 x z (FarR.ang x z y) + v3 y z (FarR.ang y z x) + v3 x y (FarR.ang x y z) ≤ c.2.2 / 2 ^ 16) :
    FarBounds 452854 473170 493487 50463 E J :=
  far_bounds sameN OneB.s3_le OneB.nb_le far1 far2 far3 far4 pair two
end SigmaFifteen.Bes
#print axioms SigmaFifteen.Bes.far_of_pairs
#print axioms SigmaFifteen.Bes.far1
