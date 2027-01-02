import Solutions.Sigma14.PartB14
/-! Part B15: soundness of a leaf. -/
namespace SigmaFourteen.PartB
open Finset

/-- side tables of a node interval of length `D` with `n` pieces; `s` and `b` are the functions of the offset that they bound -/
structure Side (S B P n D : ℕ) (s b : ℝ → ℝ) : Prop where
  hS : ∀ i, dl S i < 2 ^ 60
  hB : ∀ i, dl B i < 2 ^ 58
  hP : ∀ i, dl P i ≤ D
  hD : D ≤ 1482910
  mono0 : ∀ p q, p ≤ q → q < n → dl P (2 * p) ≤ dl P (2 * q)
  mono1 : ∀ p q, p ≤ q → q < n → dl P (2 * p + 1) ≤ dl P (2 * q + 1)
  pc : ∀ p < n, ∀ τ : ℝ, dl P (2 * p) ≤ τ → τ < dl P (2 * p + 1) → ∃ v : ℝ, 0 ≤ v ∧ v ≤ 1 ∧
    τ = (1 - v) * dl P (2 * p) + v * dl P (2 * p + 1) ∧ s τ + 2 ^ 45 ≤ (1 - v) * dl S (2 * p) + v * dl S (2 * p + 1) ∧
    b τ ≤ dl B (2 * p) ∧ b τ ≤ dl B (2 * p + 1)

/-- the offset `τ` is in one of the pieces `z, ..., z + n - 1` -/
def InPc (P z n : ℕ) (τ : ℝ) : Prop := ∃ p, z ≤ p ∧ p < z + n ∧ (dl P (2 * p) : ℝ) ≤ τ ∧ τ < dl P (2 * p + 1)

/-- `F` bounds the function `f` of two offsets and a cosine -/
def PGood (F : PairF) (nx dx ny dy : ℕ) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (h a b Hx Hy W Hw : ℕ) (k : Out), F h a b Hx Hy (2 * nx + a) (2 * ny + b) W Hw k = true → a ≤ dx → b ≤ dy →
    ∃ c x y w : ℕ, k c x y w = true ∧ (0 < x → 0 < y → 0 < w → ∀ {ξ η ζ u : ℝ}, |ξ| ≤ Hx → |η| ≤ Hy → |ζ| ≤ Hw →
      0 < 2 * nx + a + ξ → 0 < 2 * ny + b + η → 0 ≤ W + ζ →
      u * (2 * (2 * nx + a + ξ) * (2 * ny + b + η)) = (2 * nx + a + ξ) ^ 2 + (2 * ny + b + η) ^ 2 - (W + ζ) ^ 2 → |u| ≤ 1 →
      0 ≤ a + ξ → a + ξ ≤ dx → 0 ≤ b + η → b + η ≤ dy →
      f (a + ξ) (b + η) u ≤ (c - cB) + (x - lB) * ξ + (y - lB) * η + (w - lB) * ζ + (Hx + Hy + Hw))

theorem cos_range {x y w u : ℝ} (hx : 0 < x) (hy : 0 < y) (hw : 0 ≤ w) (h1 : w ≤ x + y) (h2 : x ≤ y + w) (h3 : y ≤ x + w)
    (hu : u * (2 * x * y) = x ^ 2 + y ^ 2 - w ^ 2) : |u| ≤ 1 := by
  have hp : 0 < 2 * x * y := by positivity
  rw [abs_le]; constructor
  · refine le_of_mul_le_mul_right ?_ hp
    have := mul_nonneg (by linarith : 0 ≤ x + y - w) (by linarith : 0 ≤ x + y + w); nlinarith
  · refine le_of_mul_le_mul_right ?_ hp
    have := mul_nonneg (by linarith : 0 ≤ w - x + y) (by linarith : 0 ≤ w + x - y); nlinarith

theorem cnt_le {c : ℕ} (h : cntok c = true) (hc : c < 64) {b0 b1 b2 : ℝ} :
    min b1 b2 + min b0 b2 + min b0 b1 ≤ (c % 4 : ℕ) * b0 + (c / 4 % 4 : ℕ) * b1 + (c / 16 : ℕ) * b2 := by
  have h1 := min_le_left b1 b2; have h2 := min_le_right b1 b2; have h3 := min_le_left b0 b2
  have h4 := min_le_right b0 b2; have h5 := min_le_left b0 b1; have h6 := min_le_right b0 b1
  have key : c = 36 ∨ c = 24 ∨ c = 33 ∨ c = 21 ∨ c = 9 ∨ c = 18 ∨ c = 6 := by
    revert h; revert c; decide +kernel
  rcases key with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> linarith

/-- one side: the bound `r` of the lanes -/
theorem side_bound {S B P N D z n c r l : ℕ} {s b : ℝ → ℝ} (H : Side S B P N D s b) (hz : z + n ≤ N) (hc : c ≤ 3) (hl : l < 2 ^ 48) (hr : r < 2 ^ 70)
    (h : lane (sub S z n + c * sub B z n) (sub P z n) r l (ones n) = true) {τ : ℝ} (hτ : InPc P z n τ) :
    s τ + 2 ^ 45 + c * b τ + 2 * ((l:ℝ) - BL) * τ ≤ r := by
  obtain ⟨p, p1, p2, t1, t2⟩ := hτ
  obtain ⟨v, v0, v1, e, hs, hb0, hb1⟩ := H.pc p (by omega) τ t1 t2
  have L := lane_sound H.hS H.hB (fun i => (H.hP i).trans H.hD) hc hl hr h
  have l0 := L (2 * (p - z)) (by omega)
  have l1 := L (2 * (p - z) + 1) (by omega)
  rw [show 2 * z + 2 * (p - z) = 2 * p by omega] at l0
  rw [show 2 * z + (2 * (p - z) + 1) = 2 * p + 1 by omega] at l1
  have l0' : (dl S (2 * p) + c * dl B (2 * p) + 2 * l * dl P (2 * p) : ℝ) ≤ r + 2 * BL * dl P (2 * p) := by exact_mod_cast l0
  have l1' : (dl S (2 * p + 1) + c * dl B (2 * p + 1) + 2 * l * dl P (2 * p + 1) : ℝ) ≤ r + 2 * BL * dl P (2 * p + 1) := by exact_mod_cast l1
  have a0 := mul_le_mul_of_nonneg_left l0' (by linarith : 0 ≤ 1 - v)
  have a1 := mul_le_mul_of_nonneg_left l1' v0
  have c0 : (0:ℝ) ≤ c := Nat.cast_nonneg _
  have b0 := mul_le_mul_of_nonneg_left hb0 (mul_nonneg (by linarith : 0 ≤ 1 - v) c0)
  have b1 := mul_le_mul_of_nonneg_left hb1 (mul_nonneg v0 c0)
  rw [e] at hs b0 b1 ⊢
  linarith

theorem pc_range {S B P N D z n : ℕ} {s b : ℝ → ℝ} (H : Side S B P N D s b) (hz : z + n ≤ N) {τ : ℝ} (hτ : InPc P z n τ) :
    0 < n ∧ (qlo (sub P z n) : ℝ) ≤ τ ∧ τ < qhi (sub P z n) n ∧ qhi (sub P z n) n ≤ D := by
  obtain ⟨p, p1, p2, t1, t2⟩ := hτ
  have hn : 0 < n := by omega
  rw [qlo_eq P z n hn, qhi_eq P z n hn]
  have h1 := H.mono0 z p p1 (by omega); have h2 := H.mono1 p (z + n - 1) (by omega) (by omega)
  have h1' : (dl P (2 * z) : ℝ) ≤ dl P (2 * p) := by exact_mod_cast h1
  have h2' : (dl P (2 * p + 1) : ℝ) ≤ dl P (2 * (z + n - 1) + 1) := by exact_mod_cast h2
  exact ⟨hn, by linarith, by linarith, H.hP _⟩
end SigmaFourteen.PartB
