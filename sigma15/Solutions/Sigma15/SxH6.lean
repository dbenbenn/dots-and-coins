import Solutions.Sigma15.PrStr3
import Solutions.Sigma15.SxPMrg
/-!
# A string of a cell from the strings of its parts
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Sx
open MeasureTheory SigmaFourteen Tile
open SigmaFifteen.Pr (tab gi Fs pl pl_lt pl_sub zi lp Fine FineOK lp_abs0)

theorem mrg1_ok {K a b u v u' v' m0 m1 dl rs DL RS : ℤ} (hK : 0 < K) (h : mrg1 K a b u v u' v' m0 m1 dl rs DL RS = true) :
    (dl : ℝ) + max |(u : ℝ)| |(v : ℝ)| / K ≤ DL ∧ (rs : ℝ) + max |(K * m0 - a - (u - u') : ℝ)| |(K * m1 - b - (v - v') : ℝ)| / K ≤ RS := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  simp only [mrg1, Bool.and_eq_true, decide_eq_true_eq, Nat.cast_max, Int.natCast_natAbs] at h
  obtain ⟨h1, h2⟩ := h
  have h1 : (K * dl + max |(u : ℝ)| |(v : ℝ)| : ℝ) ≤ K * DL := by exact_mod_cast h1
  have h2 : (K * rs + max |(K * m0 - a - (u - u') : ℝ)| |(K * m1 - b - (v - v') : ℝ)| : ℝ) ≤ K * RS := by exact_mod_cast h2
  constructor
  · rw [← le_sub_iff_add_le', div_le_iff₀ hK']; linarith
  · rw [← le_sub_iff_add_le', div_le_iff₀ hK']; linarith

/-- **Merging**: `A t` are the digits at the place `t` of the cell, the part `j` covers `[j / k, (j + 1) / k]` -/
theorem mrgOK_ok {n : ℕ} (hn : 0 < n) {F : Array Fs} (hk : 0 < F.size) {G : Fs} {u v : Array ℤ} (h : mrgOK n F G u v = true) {A : ℝ → ℤ → ℝ} {J : Set ℝ} (hJ : J ⊆ Set.Icc 0 1) {T : ℤ}
    (H : ∀ j < F.size, ∀ q ∈ Set.Icc (0 : ℝ) 1, (j + q) / F.size ∈ J → ∃ E ρ, Fine n T (F.getD j f0) q (A ((j + q) / F.size)) E ρ) :
    ∀ p ∈ J, ∃ E ρ, Fine n T G p (A p) E ρ := by
  intro p hp
  have hp1 := hJ hp
  have hK : (0 : ℝ) < F.size := by exact_mod_cast hk
  obtain ⟨j, hj, q, hq, e⟩ : ∃ j < F.size, ∃ q ∈ Set.Icc (0 : ℝ) 1, p = (j + q) / F.size := by
    have h0 : 0 ≤ p * F.size := mul_nonneg hp1.1 hK.le
    have h1 : p * F.size ≤ F.size := mul_le_of_le_one_left hK.le hp1.2
    rcases lt_or_ge ⌊p * F.size⌋₊ F.size with c | c
    · refine ⟨_, c, p * F.size - ⌊p * F.size⌋₊, ⟨by linarith [Nat.floor_le h0], by linarith [Nat.lt_floor_add_one (p * F.size)]⟩, ?_⟩
      field_simp; ring
    · have : (F.size : ℝ) ≤ p * F.size := (Nat.cast_le.2 c).trans (Nat.floor_le h0)
      refine ⟨F.size - 1, by omega, 1, ⟨by norm_num, le_rfl⟩, ?_⟩
      rw [Nat.cast_sub (by omega)]; field_simp; push_cast; linarith
  obtain ⟨E, ρ, f⟩ := H j hj q hq (e ▸ hp)
  rw [← e] at f
  unfold mrgOK at h
  dsimp only at h
  rw [List.all_eq_true] at h
  have h := h j (List.mem_range.2 hj)
  rw [Pr.allLt_iff] at h
  have hK' : (0 : ℤ) < F.size := by exact_mod_cast hk
  have g := fun i : ℤ => mrg1_ok hK' (h (pl n i) (pl_lt hn i))
  simp only [pl_sub hn] at g
  set f' := F.getD j f0
  let U := fun i : ℤ => (gi u (j * n + pl n i) : ℝ); let V := fun i : ℤ => (gi v (j * n + pl n i) : ℝ)
  let a := fun i : ℤ => ((F.size - j) * zi n G.m0 i + j * zi n G.m1 i : ℝ); let b := fun i : ℤ => ((F.size - j - 1) * zi n G.m0 i + (j + 1) * zi n G.m1 i : ℝ)
  have bnd : ∀ x y : ℝ, |lp q x y / F.size| ≤ max |x| |y| / F.size := fun x y => by
    rw [abs_div, abs_of_pos hK]; exact div_le_div_of_nonneg_right (lp_abs0 hq (le_max_left _ _) (le_max_right _ _)) hK.le
  have pr : ∀ i : ℤ, pl n (i + n) = pl n i := fun i => by unfold pl; rw [Int.add_emod_right]
  refine ⟨fun i => E i + lp q (U i) (V i) / F.size, fun i => ρ i + lp q (F.size * zi n f'.m0 i - a i - (U i - U (i - 1))) (F.size * zi n f'.m1 i - b i - (V i - V (i - 1))) / F.size, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · simp only [U, V]; rw [f.per, pr]
  · rw [f.eq i, e]
    simp only [lp, a, b]
    field_simp
    ring
  · refine (abs_add_le _ _).trans (le_trans (add_le_add (f.bE i) (bnd _ _)) ?_)
    have := (g i).1
    push_cast at this
    exact this
  · refine (abs_add_le _ _).trans (le_trans (add_le_add (f.bρ i) (bnd _ _)) ?_)
    have := (g i).2
    push_cast at this
    exact this
#print axioms mrgOK_ok
end SigmaFifteen.Sx
