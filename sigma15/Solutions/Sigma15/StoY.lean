import Solutions.Sigma15.StoZ
import Solutions.Sigma15.NumBlk
/-!
# A strip of distances from 0, from a rectangle that starts at one step

The tables are constant along the strip, and the offset `o` is larger by `c` in the computation: this pays for `StoZ.V_snd`.
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Sto
open MeasureTheory SigmaFourteen Finset Num Tile
/-- the offset for the step `v`: `kb / kd` bounds the sum of the coefficients of a band -/
def cOK (kb ku n c v : ℕ) : Prop := v ≤ 2 ^ 24 ∧ kb * 4 * v * 2 ^ 44 * 17321 * n ≤ 60000 * ku * c

theorem tabW_o {n : ℕ} (o c V : ℕ) (k : ℤ) : tabW (mkFmtS n 64) (o + c) V k = tabW (mkFmtS n 64) o V k - c / (2 ^ 32 * n) := by
  unfold tabW; simp only [mkFmtS]; push_cast; rw [← sub_sub, sub_div]; norm_num; ring_nf
theorem ang_o {n : ℕ} (o c V : ℕ) (k : ℤ) (γ : ℝ) : ang (tabW (mkFmtS n 64) (o + c) V) k γ = ang (tabW (mkFmtS n 64) o V) k γ - c / (2 ^ 32 * n) := by
  unfold ang; rw [tabW_o, tabW_o]; ring
theorem unitK_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (ku kd : ℕ) : 0 ≤ unitK κ ku kd := by unfold unitK; positivity

theorem pay {κ : ℝ} (hκ : 0 < κ) {kb ku kd n c v : ℕ} (hn : 0 < n) (hkd : 0 < kd) (h : cOK kb ku n c v) : κ * ((kb : ℝ) / kd * (4 * (v / 2 ^ 28))) ≤ unitK κ ku kd * (c / (2 ^ 32 * n)) := by
  have h := (Nat.cast_le (α := ℝ)).2 h.2
  push_cast at h
  have s : √3 ≤ 1.7321 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have s0 : 0 < √3 := by positivity
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have d0 : (0 : ℝ) < kd := by exact_mod_cast hkd
  unfold unitK
  rw [show κ * ((kb : ℝ) / kd * (4 * (v / 2 ^ 28))) = κ / kd * (kb * 4 * v / 2 ^ 28) by ring, show κ * 6 * ku / (2 ^ 40 * √3 * kd) * (c / (2 ^ 32 * n)) = κ / kd * (6 * ku * c / (2 ^ 72 * √3 * n)) by field_simp]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have k0 : (0 : ℝ) ≤ kb * 4 * v * n := by positivity
  nlinarith [mul_le_mul_of_nonneg_left s k0]

variable {g : GridD} {q : ℕ → Quad} {κ : ℝ} {kd ku n o c R u S v V00 V01 V10 V11 : ℕ}
theorem BlockB.lower (hκ : 0 ≤ κ) (h : BlockB g q κ kd ku n (o + c) R u S v V00 V01 V10 V11) : BlockB g q κ kd ku n o R u S v V00 V01 V10 V11 := by
  intro x hx y hy a b γ hγ k
  refine (h x hx y hy a b γ hγ k).trans (mul_le_mul_of_nonneg_left ?_ (unitK_nonneg hκ ku kd))
  simp only [ang_o]
  have : (0 : ℝ) ≤ c / (2 ^ 32 * n) := by positivity
  linarith
theorem mem_step {v : ℕ} (hv : v ≤ 2 ^ 24) : (mkCell v 0).r1 = v / 2 ^ 28 ∧ (mkCell v 0).r1 ≤ 1 / 16 := by
  have e : (mkCell v 0).r1 = v / 2 ^ 28 := by simp [Cell.r1, mkCell]
  refine ⟨e, ?_⟩
  rw [e, div_le_div_iff₀ (by positivity) (by norm_num)]
  have : (v : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hv
  linarith
theorem strip_snd (hb : 1 ≤ g.bd 0) (hm : Monotone g.bd) {kb : ℕ} (hK : ∀ l < g.L, ∑ i, ∑ j, |(q l).K i j| ≤ (kb : ℝ) / kd) (hκ : 0 < κ) (hn : 0 < n) (hkd : 0 < kd) (hc : cOK kb ku n c v)
    (e0 : V00 = V01) (e1 : V10 = V11) (h : BlockB g q κ kd ku n (o + c) R u v v V00 V01 V10 V11) : BlockB g q κ kd ku n o R u 0 v V00 V01 V10 V11 := by
  subst e0 e1
  intro x hx y hy a b γ hγ k
  push_cast at b ⊢
  rw [zero_add] at b ⊢
  have u0 := unitK_nonneg hκ.le ku kd
  have z0 : (0 : ℝ) ≤ c / (2 ^ 32 * n) := by positivity
  have v0 : (0 : ℝ) < v := by
    rcases Nat.eq_zero_or_pos v with rfl | h
    · simp at b
    · exact_mod_cast h
  rcases le_total ((v : ℝ)) (256 * v * y) with k1 | k1
  · have y1 : 1 ≤ 256 * y := by nlinarith
    have H := h x hx (y - 1 / 256) ⟨by linarith, by linarith [hy.2]⟩ a (by nlinarith) γ hγ k
    rw [show (v : ℝ) + 256 * v * (y - 1 / 256) = 256 * v * y by ring] at H
    refine H.trans (mul_le_mul_of_nonneg_left ?_ u0)
    simp only [ang_o]; nlinarith
  · obtain ⟨r1, r2⟩ := mem_step hc.1
    have H := h x hx 0 ⟨le_rfl, zero_le_one⟩ a (by simpa using v0) γ hγ k
    rw [mul_zero, add_zero] at H
    have Z := V_snd hb hm hK (by positivity) r2 (s := 256 * v * y / 2 ^ 28) (s' := (v : ℝ) / 2 ^ 28) (by positivity) (by rw [r1]; gcongr) (by positivity) r1.ge
      ((R + 256 * u * x) / 2 ^ 28) (2 * Real.pi * ((k + γ) / n))
    rw [r1] at Z
    have P := pay hκ hn hkd hc
    have Z := mul_le_mul_of_nonneg_left Z hκ.le
    simp only [ang_o] at H
    generalize ang (tabW (mkFmtS n 64) o V00) k γ = A at H ⊢
    generalize ang (tabW (mkFmtS n 64) o V10) k γ = B at H ⊢
    have E : unitK κ ku kd * ((1 - x) * (1 - 0) * (A - c / (2 ^ 32 * n)) + (1 - x) * 0 * (A - c / (2 ^ 32 * n)) + x * (1 - 0) * (B - c / (2 ^ 32 * n)) + x * 0 * (B - c / (2 ^ 32 * n))) =
        unitK κ ku kd * ((1 - x) * (1 - y) * A + (1 - x) * y * A + x * (1 - y) * B + x * y * B) - unitK κ ku kd * (c / (2 ^ 32 * n)) := by ring
    rw [E] at H
    linarith
theorem strip_fst (hb : 1 ≤ g.bd 0) (hm : Monotone g.bd) {kb : ℕ} (hK : ∀ l < g.L, ∑ i, ∑ j, |(q l).K i j| ≤ (kb : ℝ) / kd) (hκ : 0 < κ) (hn : 0 < n) (hkd : 0 < kd) (hc : cOK kb ku n c u)
    (e0 : V00 = V10) (e1 : V01 = V11) (h : BlockB g q κ kd ku n (o + c) u u S v V00 V01 V10 V11) : BlockB g q κ kd ku n o 0 u S v V00 V01 V10 V11 := by
  subst e0 e1
  intro x hx y hy b a γ hγ k
  push_cast at b ⊢
  rw [zero_add] at b ⊢
  have u0 := unitK_nonneg hκ.le ku kd
  have z0 : (0 : ℝ) ≤ c / (2 ^ 32 * n) := by positivity
  have v0 : (0 : ℝ) < u := by
    rcases Nat.eq_zero_or_pos u with rfl | h
    · simp at b
    · exact_mod_cast h
  rcases le_total ((u : ℝ)) (256 * u * x) with k1 | k1
  · have y1 : 1 ≤ 256 * x := by nlinarith
    have H := h (x - 1 / 256) ⟨by linarith, by linarith [hx.2]⟩ y hy (by nlinarith) a γ hγ k
    rw [show (u : ℝ) + 256 * u * (x - 1 / 256) = 256 * u * x by ring] at H
    refine H.trans (mul_le_mul_of_nonneg_left ?_ u0)
    simp only [ang_o]; nlinarith
  · obtain ⟨r1, r2⟩ := mem_step hc.1
    have H := h 0 ⟨le_rfl, zero_le_one⟩ y hy (by simpa using v0) a γ hγ k
    rw [mul_zero, add_zero] at H
    have Z := V_fst hb hm hK (by positivity) r2 (r := 256 * u * x / 2 ^ 28) (r' := (u : ℝ) / 2 ^ 28) (by positivity) (by rw [r1]; gcongr) (by positivity) r1.ge
      ((S + 256 * v * y) / 2 ^ 28) (2 * Real.pi * ((k + γ) / n))
    rw [r1] at Z
    have P := pay hκ hn hkd hc
    have Z := mul_le_mul_of_nonneg_left Z hκ.le
    simp only [ang_o] at H
    generalize ang (tabW (mkFmtS n 64) o V00) k γ = A at H ⊢
    generalize ang (tabW (mkFmtS n 64) o V01) k γ = B at H ⊢
    have E : unitK κ ku kd * ((1 - 0) * (1 - y) * (A - c / (2 ^ 32 * n)) + (1 - 0) * y * (B - c / (2 ^ 32 * n)) + 0 * (1 - y) * (A - c / (2 ^ 32 * n)) + 0 * y * (B - c / (2 ^ 32 * n))) =
        unitK κ ku kd * ((1 - x) * (1 - y) * A + (1 - x) * y * B + x * (1 - y) * A + x * y * B) - unitK κ ku kd * (c / (2 ^ 32 * n)) := by ring
    rw [E] at H
    linarith
end SigmaFifteen.Sto
#print axioms SigmaFifteen.Sto.strip_snd
#print axioms SigmaFifteen.Sto.strip_fst
