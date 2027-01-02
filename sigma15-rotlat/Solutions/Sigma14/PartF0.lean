import Solutions.Sigma14.PartC1
/-!
# Affine quadtree bounds of the shortfall: the vocabulary

A quadtree over the triangle `0 ≤ q ≤ p / 3`, `p ≤ 1` in `(p, q)` coordinates.  A node of level `k` with indices `i, j` is the box
`p ∈ [i 2⁻ᵏ, (i + 1) 2⁻ᵏ]`, `q ∈ [j 2⁻⁽ᵏ⁺¹⁾, (j + 1) 2⁻⁽ᵏ⁺¹⁾]`, with centre `c = ((i + 1/2) 2⁻ᵏ, (j + 1/2) 2⁻⁽ᵏ⁺¹⁾)`.
A leaf carries a 64-bit entry `e`: `ta = e % 2²⁴`, `tb1 = (e / 2²⁴) % 2²⁰`, `tb2 = e / 2⁴⁴`, and claims, for every `x` within the half sides
`Hp = 2⁻⁽ᵏ⁺¹⁾ + s`, `Hq = 2⁻⁽ᵏ⁺²⁾ + s / √3` of the centre,
`K x ≤ (ta + 2⁸ (tb1 − 2¹⁹)(x.1 − c.1) + 2⁸ (tb2 − 2¹⁹)(x.2 − c.2)) / (3072 · 2¹⁶)`.
-/
set_option autoImplicit false
namespace SigmaFourteen.PartF
open SigmaFourteen

/-- the quadtree; the children of a node are in the order `(i & 1) + 2 (j & 1)` -/
inductive QT : Type
  | out : QT
  | leaf (e : ℕ) : QT
  | node (c0 c1 c2 c3 : QT) : QT

def ta (e : ℕ) : ℕ := e % 2 ^ 24
def tb1 (e : ℕ) : ℕ := e / 2 ^ 24 % 2 ^ 20
def tb2 (e : ℕ) : ℕ := e / 2 ^ 44

/-- the centre of the box `(k, i, j)` -/
noncomputable def qc (k i j : ℕ) : PQ := (((i : ℝ) + 1 / 2) / 2 ^ k, ((j : ℝ) + 1 / 2) / 2 ^ (k + 1))
/-- the half sides of the box `(k, i, j)` with margin `s` -/
noncomputable def qHp (s : ℝ) (k : ℕ) : ℝ := 1 / 2 ^ (k + 1) + s
noncomputable def qHq (s : ℝ) (k : ℕ) : ℝ := 1 / 2 ^ (k + 2) + s / √3

/-- the affine bound of the entry `e` of the box `(k, i, j)` at the point `x` -/
noncomputable def qaff (e k i j : ℕ) (x : PQ) : ℝ :=
  ((ta e : ℝ) + 2 ^ 8 * ((tb1 e : ℝ) - 2 ^ 19) * (x.1 - (qc k i j).1) + 2 ^ 8 * ((tb2 e : ℝ) - 2 ^ 19) * (x.2 - (qc k i j).2)) / (3072 * 2 ^ 16)

/-- every leaf of the tree `t` placed at `(k, i, j)` bounds `K` on its box (enlarged by the margin `s`) -/
def QOK (s : ℝ) : QT → ℕ → ℕ → ℕ → Prop
  | QT.out, _, _, _ => True
  | QT.leaf e, k, i, j => ∀ x : PQ, |x.1 - (qc k i j).1| ≤ qHp s k → |x.2 - (qc k i j).2| ≤ qHq s k → K x ≤ qaff e k i j x
  | QT.node c0 c1 c2 c3, k, i, j =>
      QOK s c0 (k + 1) (2 * i) (2 * j) ∧ QOK s c1 (k + 1) (2 * i + 1) (2 * j) ∧
      QOK s c2 (k + 1) (2 * i) (2 * j + 1) ∧ QOK s c3 (k + 1) (2 * i + 1) (2 * j + 1)

end SigmaFourteen.PartF
