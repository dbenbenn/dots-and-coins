import Solutions.Sigma15.StoZ2
import Solutions.Sigma15.StoY
/-!
# A strip of distances from 0, from a rectangle that starts at any distance `s1`

As `StoY`, with the constant of `StoZ2`: the rectangle begins at `s1 ≤ 2^28 / 2000` with its own step `v`, the strip is `[0, 256 v']` with `256 v' ≤ s1 + 256 v`.
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Sto
open MeasureTheory SigmaFourteen Finset Num Tile
/-- the offset for the start `s1`: `kb / (10^6 kd)` bounds the sum of `κ_l w_l` over the bands -/
def cOK2 (kb ku n c s1 : ℕ) : Prop := 0 < s1 ∧ s1 ≤ 134217 ∧ kb * s1 * 2 ^ 44 * 17321 * n ≤ 60000000000 * ku * c
theorem pay2 {κ : ℝ} (hκ : 0 < κ) {kb ku kd n c s1 : ℕ} (hn : 0 < n) (hkd : 0 < kd) (h : cOK2 kb ku n c s1) : κ * ((kb : ℝ) / (1000000 * kd) * (s1 / 2 ^ 28)) ≤ unitK κ ku kd * (c / (2 ^ 32 * n)) := by
  have h := (Nat.cast_le (α := ℝ)).2 h.2.2
  push_cast at h
  have s : √3 ≤ 1.7321 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have s0 : 0 < √3 := by positivity
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have d0 : (0 : ℝ) < kd := by exact_mod_cast hkd
  unfold unitK
  rw [show κ * ((kb : ℝ) / (1000000 * kd) * (s1 / 2 ^ 28)) = κ / kd * (kb * s1 / (1000000 * 2 ^ 28)) by field_simp, show κ * 6 * ku / (2 ^ 40 * √3 * kd) * (c / (2 ^ 32 * n)) = κ / kd * (6 * ku * c / (2 ^ 72 * √3 * n)) by field_simp]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have k0 : (0 : ℝ) ≤ kb * s1 * n := by positivity
  nlinarith [mul_le_mul_of_nonneg_left s k0]
/-- a place in the rectangle -/
theorem place {s1 v : ℕ} {S : ℝ} (h1 : (s1 : ℝ) ≤ S) (h2 : S ≤ s1 + 256 * v) : ∃ y ∈ Set.Icc (0 : ℝ) 1, (s1 : ℝ) + 256 * v * y = S := by
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    push_cast at h2 ⊢; linarith
  · have v0 : (0 : ℝ) < 256 * v := by have : (0 : ℝ) < v := by exact_mod_cast hv
                                      linarith
    exact ⟨(S - s1) / (256 * v), ⟨div_nonneg (by linarith) v0.le, (div_le_one v0).2 (by linarith)⟩, by rw [mul_div_cancel₀ _ v0.ne']; ring⟩

variable {g : GridD} {q : ℕ → Quad} {κ : ℝ} {kd ku n o c R u S v s1 v' V00 V01 V10 V11 : ℕ}
theorem strip_snd2 (hb : 1 ≤ g.bd 0) (hm : Monotone g.bd) {kb : ℕ} {κl w : ℕ → ℝ} (hK : ∀ l < g.L, Kb (q l) (κl l)) (hw : ∀ l < g.L, Wid g.bd l (w l)) (hs : ∑ l ∈ range g.L, κl l * w l ≤ (kb : ℝ) / (1000000 * kd))
    (hκ : 0 < κ) (hn : 0 < n) (hkd : 0 < kd) (hc : cOK2 kb ku n c s1) (hv : 256 * v' ≤ s1 + 256 * v)
    (e0 : V00 = V01) (e1 : V10 = V11) (h : BlockB g q κ kd ku n (o + c) R u s1 v V00 V01 V10 V11) : BlockB g q κ kd ku n o R u 0 v' V00 V01 V10 V11 := by
  subst e0 e1
  intro x hx y hy a b γ hγ k
  have hv := (Nat.cast_le (α := ℝ)).2 hv
  push_cast at b hv ⊢
  rw [zero_add] at b ⊢
  have u0 := unitK_nonneg hκ.le ku kd
  have z0 : (0 : ℝ) ≤ c / (2 ^ 32 * n) := by positivity
  have v0 : (0 : ℝ) < s1 := by exact_mod_cast hc.1
  have yy : 256 * (v' : ℝ) * y ≤ 256 * v' := mul_le_of_le_one_right (by positivity) hy.2
  -- the rectangle at the place `y'`
  have H : ∀ y' ∈ Set.Icc (0 : ℝ) 1, -(κ * Vterm g.L g.bd q ((R + 256 * u * x) / 2 ^ 28) ((s1 + 256 * v * y') / 2 ^ 28) (2 * Real.pi * ((k + γ) / n))) ≤
      unitK κ ku kd * ((1 - x) * (1 - y) * ang (tabW (mkFmtS n 64) o V00) k γ + (1 - x) * y * ang (tabW (mkFmtS n 64) o V00) k γ + x * (1 - y) * ang (tabW (mkFmtS n 64) o V10) k γ + x * y * ang (tabW (mkFmtS n 64) o V10) k γ) -
        unitK κ ku kd * (c / (2 ^ 32 * n)) := fun y' hy' => by
    refine (h x hx y' hy' a (by have := hy'.1; positivity) γ hγ k).trans (le_of_eq ?_)
    simp only [ang_o]; ring
  rcases le_total (s1 : ℝ) (256 * v' * y) with k1 | k1
  · obtain ⟨y', hy', e⟩ := place k1 (yy.trans hv)
    have H := H y' hy'
    rw [e] at H
    linarith [mul_nonneg u0 z0]
  · have H := H 0 ⟨le_rfl, zero_le_one⟩
    rw [mul_zero, add_zero] at H
    have r2 : (s1 : ℝ) / 2 ^ 28 ≤ 1 / 2000 := by
      have : (s1 : ℝ) ≤ 134217 := by exact_mod_cast hc.2.1
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have Z := V_snd2 hb hm hK hw r2 (s := 256 * v' * y / 2 ^ 28) (s' := (s1 : ℝ) / 2 ^ 28) (by positivity) (by gcongr) (by positivity) le_rfl
      ((R + 256 * u * x) / 2 ^ 28) (2 * Real.pi * ((k + γ) / n))
    have Z := mul_le_mul_of_nonneg_left (Z.trans (mul_le_mul_of_nonneg_right hs (by positivity))) hκ.le
    have P := pay2 hκ hn hkd hc
    linarith
theorem strip_fst2 (hb : 1 ≤ g.bd 0) (hm : Monotone g.bd) {kb : ℕ} {κl w : ℕ → ℝ} (hK : ∀ l < g.L, Kb (q l) (κl l)) (hw : ∀ l < g.L, Wid g.bd l (w l)) (hs : ∑ l ∈ range g.L, κl l * w l ≤ (kb : ℝ) / (1000000 * kd))
    (hκ : 0 < κ) (hn : 0 < n) (hkd : 0 < kd) (hc : cOK2 kb ku n c s1) (hv : 256 * v' ≤ s1 + 256 * u)
    (e0 : V00 = V10) (e1 : V01 = V11) (h : BlockB g q κ kd ku n (o + c) s1 u S v V00 V01 V10 V11) : BlockB g q κ kd ku n o 0 v' S v V00 V01 V10 V11 := by
  subst e0 e1
  intro x hx y hy b a γ hγ k
  have hv := (Nat.cast_le (α := ℝ)).2 hv
  push_cast at b hv ⊢
  rw [zero_add] at b ⊢
  have u0 := unitK_nonneg hκ.le ku kd
  have z0 : (0 : ℝ) ≤ c / (2 ^ 32 * n) := by positivity
  have v0 : (0 : ℝ) < s1 := by exact_mod_cast hc.1
  have yy : 256 * (v' : ℝ) * x ≤ 256 * v' := mul_le_of_le_one_right (by positivity) hx.2
  have H : ∀ x' ∈ Set.Icc (0 : ℝ) 1, -(κ * Vterm g.L g.bd q ((s1 + 256 * u * x') / 2 ^ 28) ((S + 256 * v * y) / 2 ^ 28) (2 * Real.pi * ((k + γ) / n))) ≤
      unitK κ ku kd * ((1 - x) * (1 - y) * ang (tabW (mkFmtS n 64) o V00) k γ + (1 - x) * y * ang (tabW (mkFmtS n 64) o V01) k γ + x * (1 - y) * ang (tabW (mkFmtS n 64) o V00) k γ + x * y * ang (tabW (mkFmtS n 64) o V01) k γ) -
        unitK κ ku kd * (c / (2 ^ 32 * n)) := fun x' hx' => by
    refine (h x' hx' y hy (by have := hx'.1; positivity) a γ hγ k).trans (le_of_eq ?_)
    simp only [ang_o]; ring
  rcases le_total (s1 : ℝ) (256 * v' * x) with k1 | k1
  · obtain ⟨x', hx', e⟩ := place k1 (yy.trans hv)
    have H := H x' hx'
    rw [e] at H
    linarith [mul_nonneg u0 z0]
  · have H := H 0 ⟨le_rfl, zero_le_one⟩
    rw [mul_zero, add_zero] at H
    have r2 : (s1 : ℝ) / 2 ^ 28 ≤ 1 / 2000 := by
      have : (s1 : ℝ) ≤ 134217 := by exact_mod_cast hc.2.1
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have Z := V_fst2 hb hm hK hw r2 (r := 256 * v' * x / 2 ^ 28) (r' := (s1 : ℝ) / 2 ^ 28) (by positivity) (by gcongr) (by positivity) le_rfl
      ((S + 256 * v * y) / 2 ^ 28) (2 * Real.pi * ((k + γ) / n))
    have Z := mul_le_mul_of_nonneg_left (Z.trans (mul_le_mul_of_nonneg_right hs (by positivity))) hκ.le
    have P := pay2 hκ hn hkd hc
    linarith
end SigmaFifteen.Sto
#print axioms SigmaFifteen.Sto.strip_snd2
#print axioms SigmaFifteen.Sto.strip_fst2
