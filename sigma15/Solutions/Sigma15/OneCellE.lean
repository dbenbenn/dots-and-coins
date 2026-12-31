import Solutions.Sigma15.OneCellD
import Solutions.Sigma15.OneWtP
import Solutions.Sigma15.OneLineP
/-! # The one-partner bound by arcs: the environment of the program and the rule with twelve bands -/
set_option autoImplicit false
open MeasureTheory SigmaFourteen Finset
namespace SigmaFifteen.One
open SigmaFifteen SigmaFifteen.OneArc
noncomputable section

theorem mkEnv_ok {lev s levS levM : ℕ} (h1 : lev + 5 ≤ Dm) (h2 : s + levS + 5 ≤ Dm) (h3 : levM ≤ Dm) : EnvOK (mkEnv lev s levS levM) uD vD (tD 1) := by
  have h1' : 0 + lev + 5 ≤ Dm := by omega
  refine ⟨mkTab_ok, mkTree_ok h1', ?_, by change lev ≤ Dm; omega, ?_, mkTreeM_ok h3, W0_ok h3, ?_⟩
  · by_cases hs : s = 0
    · subst hs; exact mkTree_ok h1'
    · have e1 : (mkEnv lev s levS levM).ts = mkTree s levS := by
        change (if s = 0 then mkTree 0 lev else if s = 0 then #[] else mkTree s levS) = _; rw [if_neg hs, if_neg hs]
      have e2 : (mkEnv lev s levS levM).levS = levS := if_neg hs
      rw [e1, e2]; exact mkTree_ok h2
  · by_cases hs : s = 0
    · subst hs; change 0 + lev ≤ Dm; omega
    · have e2 : (mkEnv lev s levS levM).levS = levS := if_neg hs
      rw [e2]; change s + levS ≤ Dm; omega
  · have h : 1 ≤ Dm := by omega
    refine (mkC_ok h).trans (le_of_eq ?_)
    rw [setIntegral_congr_set Hs_ae_eq]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero mHB Set.inter_subset_left fun y hy => tD_zero 1 hy.1 (not_le.1 fun h => hy.2 ⟨hy.1, h⟩)

/-- the bands `|y|² ∈ [1 + l/36, 1 + (l+1)/36)`, `l < 12`, and the sums of coefficients of the rule -/
structure Rule (b : ℕ → ℝ) (q : ℕ → Quad) : Prop where
  b : ∀ l, b l = 1 + l / 36
  aN : ∀ l < 12, (q l).aN = dU l
  aM : ∀ l < 12, (q l).aM = dA l

theorem bn_eq {b : ℕ → ℝ} (hb : ∀ l, b l = 1 + l / 36) {l : ℕ} {y : PQ} (h : y ∈ HalfBand b l) : bn y = l := by
  obtain ⟨⟨-, h1, h2⟩, -⟩ := h
  rw [hb] at h1 h2
  have : ⌊36 * nsq y⌋₊ = l + 36 := (Nat.floor_eq_iff (by unfold nsq; positivity)).2 ⟨by push_cast; linarith, by push_cast at h2 ⊢; linarith⟩
  rw [bn, this, Nat.add_sub_cancel]

theorem dens_int {f : PQ → ℝ} (h : Dens f) {B : Set PQ} (hB : volume B ≠ ⊤) (mB : MeasurableSet B) : IntegrableOn f B := by
  have := int_bdd (u := fun _ => (1 : ℝ)) mB (integrableOn_const hB) h.meas (C := 1) fun y _ => by rw [abs_of_nonneg (h.nn y)]; exact h.le y
  simpa using this

theorem dens_rule {b : ℕ → ℝ} {q : ℕ → Quad} (R : Rule b q) : DensOK 12 b q uD vD (tD 1) := by
  have b1 : 1 ≤ b 0 := by rw [R.b]; simp
  have m : Monotone b := fun i j h => by rw [R.b, R.b]; have : (i : ℝ) ≤ j := by exact_mod_cast h
                                         linarith
  have sub := HalfBand_subset b1 m
  refine ⟨by rw [R.b]; simp, m, by rw [R.b]; norm_num, dens_int uD_ok HB_ne_top mHB, dens_int vD_ok HB_ne_top mHB, dens_int (tD_ok 1) Hs_ne_top measurableSet_Hs, ?_, ?_, ?_,
    uD_ok.nn, vD_ok.nn, fun y h h1 => vD_zero h h1⟩
  · intro l hl; filter_upwards [uD_ge_ae] with y h hy
    rw [R.aN l hl, ← bn_eq R.b hy]; exact h (sub l hy)
  · intro l hl; filter_upwards [vD_le_ae] with y h hy
    rw [R.aM l hl, ← bn_eq R.b hy]; exact h (sub l hy)
  · intro l hl; filter_upwards [tD_le_ae 1] with y h hy
    rw [Quad.cc, R.aN l hl, R.aM l hl, ← bn_eq R.b hy]; exact h (sub l hy)
end
end SigmaFifteen.One
