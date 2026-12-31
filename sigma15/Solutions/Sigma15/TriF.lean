import Solutions.Sigma15.TriC4
import Solutions.Sigma15.TriK7
import Solutions.Sigma15.TriK6
import Solutions.Sigma15.OneRule
import Solutions.Sigma15.Main
/-! # `Facts` for fifteen points from the evaluated checks -/
set_option autoImplicit false
namespace SigmaFifteen.Tri
open Real SigmaFourteen K

/-- **Everything but the pair table**: the certificate `I`, the runs `l` of the one-partner bound, the runs of the triangle check. -/
theorem facts_of_runs {I : Inp} {tv : ℕ → ℕ → ℕ → ℕ} {raise : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {T : ℝ → ℝ → ℝ → ℝ} (hT : TOK I.X I.Y I.oT tv raise T)
    {L : ℕ} {b : ℕ → ℝ} {q : ℕ → Quad} (start : 1 ≤ b 0) (mono : Monotone b) (valid : ∀ l < L, (q l).Valid 15)
    (const : 10000 * √3 * (2 * (((15 : ℕ) : ℝ) - 1) / ((15 : ℕ) : ℝ) - Cterm L b q) ≤ I.c0 / 2 ^ 32)
    (pair : ∀ r s θ : ℝ, 0 < s → s ≤ r → r ≤ 4 * (((15 : ℕ) : ℝ) - 1) → 0 ≤ θ → θ ≤ π → -(10000 * √3 * Vterm L b q r s θ) ≤ T r s θ)
    {l : List Rn} (H : ∀ R ∈ l, R.run.OK L b q) (hj : SigmaFifteen.One.joined (l.map Rn.run) 0 1879048193 = true)
    (h : (I.chk && decide (0 < I.c.NM) && okV I.X I.V l) = true) (hT2 : (mkDat I tv raise).T < 2 ^ 62) (k0 : ℕ)
    (h0 : ∀ i, 1 ≤ i → i + 1 < (mkDat I tv raise).m → ∃ i0 i1, i0 ≤ i ∧ i < i1 ∧ (mkDat I tv raise).run k0 i0 i1 = true)
    (h1 : ∀ i, 1 ≤ i → i + 1 < (mkDat I tv raise).m → ∃ i0 i1, i0 ≤ i ∧ i < i1 ∧ (mkDat I tv raise).runT k0 i0 i1 = true) :
    Facts 15 L b q I.c.cert (10000 * √3) (I.c0 / 2 ^ 32) (Sv I.X I.V) T := by
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨c1, c2⟩, c3⟩ := h
  exact ⟨by positivity, start, mono, valid, c2, const, one_of_okV (I.chk_ok c1).incX (I.chk_ok c1).top c3 hj H, pair, tri_of_runs (mkDat_ok c1 hT) hT2 k0 h0 h1⟩
/-- **Fifteen points** from the same. -/
theorem fifteen_of_runs {I : Inp} {tv : ℕ → ℕ → ℕ → ℕ} {raise : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {T : ℝ → ℝ → ℝ → ℝ} (hT : TOK I.X I.Y I.oT tv raise T)
    {L : ℕ} {b : ℕ → ℝ} {q : ℕ → Quad} (start : 1 ≤ b 0) (mono : Monotone b) (valid : ∀ l < L, (q l).Valid 15)
    (const : 10000 * √3 * (2 * (((15 : ℕ) : ℝ) - 1) / ((15 : ℕ) : ℝ) - Cterm L b q) ≤ I.c0 / 2 ^ 32)
    (pair : ∀ r s θ : ℝ, 0 < s → s ≤ r → r ≤ 4 * (((15 : ℕ) : ℝ) - 1) → 0 ≤ θ → θ ≤ π → -(10000 * √3 * Vterm L b q r s θ) ≤ T r s θ)
    {l : List Rn} (H : ∀ R ∈ l, R.run.OK L b q) (hj : SigmaFifteen.One.joined (l.map Rn.run) 0 1879048193 = true)
    (h : (I.chk && decide (0 < I.c.NM) && okV I.X I.V l) = true) (hT2 : (mkDat I tv raise).T < 2 ^ 62) (k0 : ℕ)
    (h0 : ∀ i, 1 ≤ i → i + 1 < (mkDat I tv raise).m → ∃ i0 i1, i0 ≤ i ∧ i < i1 ∧ (mkDat I tv raise).run k0 i0 i1 = true)
    (h1 : ∀ i, 1 ≤ i → i + 1 < (mkDat I tv raise).m → ∃ i0 i1, i0 ≤ i ∧ i < i1 ∧ (mkDat I tv raise).runT k0 i0 i1 = true) :
    15 ≤ BundoNakai.sigma := (fifteen_points_of_facts (facts_of_runs hT start mono valid const pair H hj h hT2 k0 h0 h1)).2
end SigmaFifteen.Tri
#print axioms SigmaFifteen.Tri.fifteen_of_runs
