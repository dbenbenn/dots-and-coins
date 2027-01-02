import Solutions.Sigma14.PartC1
import Mathlib.Analysis.Real.Pi.Bounds
/-!
# The circle sums by whole arcs: geometry of one piece

An arc `[a, a+Δ]` of the circle of radius `r` is mapped by an isometry `x ↦ L x + o` of the torus into one box of the table;
it stays within `|r - r0| + r0 Δ² / 8` of the chord of the circle of radius `r0` (in the norm `nsq`).
-/
set_option autoImplicit false
namespace SigmaFourteen.PartH
open MeasureTheory Set

/-- the linear isometries `⟨c, -3σs, s, σc⟩` of `PQ` (rotations for `σ = 1`, reflections for `σ = -1`) -/
def Lm (c s σ : ℝ) (x : PQ) : PQ := (c * x.1 - 3 * σ * s * x.2, s * x.1 + σ * c * x.2)

lemma nsq_smul (k : ℝ) (v : PQ) : nsq (k • v) = k ^ 2 * nsq v := by
  simp only [nsq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

lemma Lm_nsq {c s σ : ℝ} (hcs : c ^ 2 + 3 * s ^ 2 = 1) (hσ : σ ^ 2 = 1) (x : PQ) : nsq (Lm c s σ x) = nsq x := by
  simp only [nsq, Lm]
  have : (c * x.1 - 3 * σ * s * x.2) ^ 2 + 3 * (s * x.1 + σ * c * x.2) ^ 2 = (c ^ 2 + 3 * s ^ 2) * x.1 ^ 2 + 3 * σ ^ 2 * (c ^ 2 + 3 * s ^ 2) * x.2 ^ 2 := by ring
  rw [this, hcs, hσ]; ring

lemma Lm_comb (c s σ u v : ℝ) (x y : PQ) : Lm c s σ (u • x + v • y) = u • Lm c s σ x + v • Lm c s σ y := by
  ext <;> simp only [Lm, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

lemma nsq_circ' (r α : ℝ) : nsq (circ r α) = r ^ 2 := by
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have h0 : (√3 : ℝ) ≠ 0 := by positivity
  simp only [nsq, circ]
  field_simp
  rw [h3]
  nlinarith [Real.sin_sq_add_cos_sq α]

lemma circ_chord (r a Δ t : ℝ) (h0 : 0 < Δ) (h2 : Δ ≤ 2) :
    circ r (a + t) = (r * Real.sin (Δ - t) / Real.sin Δ) • circ 1 a + (r * Real.sin t / Real.sin Δ) • circ 1 (a + Δ) := by
  have hs : 0 < Real.sin Δ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_gt_d2])
  have h3 : (0 : ℝ) < √3 := by positivity
  ext
  · simp only [circ, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    field_simp
    simp only [Real.cos_add, Real.sin_sub]
    ring
  · simp only [circ, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    field_simp
    simp only [Real.sin_add, Real.sin_sub]
    ring


lemma circ_smul (r x : ℝ) : circ r x = r • circ 1 x := by
  ext <;> simp [circ, mul_div_assoc]

lemma Lm_smul (c s σ u : ℝ) (x : PQ) : Lm c s σ (u • x) = u • Lm c s σ x := by
  ext <;> simp only [Lm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

lemma kappa_bd (Δ t : ℝ) (h0 : 0 < Δ) (h2 : Δ ≤ 2) (ht0 : 0 ≤ t) (ht : t ≤ Δ) :
    0 < Real.sin (Δ - t) + Real.sin t ∧ 1 - Δ ^ 2 / 8 ≤ Real.sin Δ / (Real.sin (Δ - t) + Real.sin t) ∧
      Real.sin Δ / (Real.sin (Δ - t) + Real.sin t) ≤ 1 := by
  have hpi := Real.pi_gt_d2
  have hh : 0 < Real.sin (Δ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have p0 : 0 < Real.cos (Δ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have e1 : Real.sin Δ = 2 * Real.sin (Δ / 2) * Real.cos (Δ / 2) := by
    have := Real.sin_two_mul (Δ / 2)
    rw [show 2 * (Δ / 2) = Δ by ring] at this; linarith
  have e2 : Real.sin (Δ - t) + Real.sin t = 2 * Real.sin (Δ / 2) * Real.cos (Δ / 2 - t) := by
    have a1 := Real.sin_add (Δ / 2) (Δ / 2 - t)
    have a2 := Real.sin_sub (Δ / 2) (Δ / 2 - t)
    rw [show Δ / 2 + (Δ / 2 - t) = Δ - t by ring] at a1
    rw [show Δ / 2 - (Δ / 2 - t) = t by ring] at a2
    rw [a1, a2]; ring
  have q1 : Real.cos (Δ / 2 - t) ≤ 1 := Real.cos_le_one _
  have q0 : Real.cos (Δ / 2) ≤ Real.cos (Δ / 2 - t) := by
    rw [← Real.cos_abs (Δ / 2 - t)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) (by rw [abs_le]; constructor <;> linarith)
  have q2 : 1 - (Δ / 2) ^ 2 / 2 ≤ Real.cos (Δ / 2) := Real.one_sub_sq_div_two_le_cos
  have qp : 0 < Real.cos (Δ / 2 - t) := lt_of_lt_of_le p0 q0
  rw [e2, e1]
  refine ⟨by positivity, ?_, ?_⟩
  · have : 2 * Real.sin (Δ / 2) * Real.cos (Δ / 2) / (2 * Real.sin (Δ / 2) * Real.cos (Δ / 2 - t)) = Real.cos (Δ / 2) / Real.cos (Δ / 2 - t) := by
      field_simp
    rw [this, le_div_iff₀ qp]
    nlinarith
  · rw [div_le_one (by positivity)]
    nlinarith [mul_pos hh p0]


lemma near_chord {c s σ : ℝ} (hcs : c ^ 2 + 3 * s ^ 2 = 1) (hσ : σ ^ 2 = 1) (o : PQ) {r r0 a Δ t : ℝ}
    (h0 : 0 < Δ) (h2 : Δ ≤ 2) (ht0 : 0 ≤ t) (ht : t ≤ Δ) (hr0 : 0 < r0) :
    ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧
      nsq (Lm c s σ (circ r (a + t)) + o - ((1 - lam) • (Lm c s σ (circ r0 a) + o) + lam • (Lm c s σ (circ r0 (a + Δ)) + o)))
        ≤ (|r - r0| + r0 * Δ ^ 2 / 8) ^ 2 := by
  obtain ⟨hS, k1, k2⟩ := kappa_bd Δ t h0 h2 ht0 ht
  have hpi := Real.pi_gt_d2
  have hsd : 0 < Real.sin Δ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have s1 : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith)
  have s2 : 0 ≤ Real.sin (Δ - t) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  generalize hSd : Real.sin (Δ - t) + Real.sin t = S at hS k1 k2
  have hSd' : S = Real.sin (Δ - t) + Real.sin t := hSd.symm
  refine ⟨Real.sin t / S, by positivity, ?_, ?_⟩
  · rw [div_le_one hS]; linarith
  set va := Lm c s σ (circ 1 a) with hva
  set vb := Lm c s σ (circ 1 (a + Δ)) with hvb
  have hch := circ_chord 1 a Δ t h0 h2
  have e2 : Lm c s σ (circ 1 (a + t)) = (Real.sin (Δ - t) / Real.sin Δ) • va + (Real.sin t / Real.sin Δ) • vb := by
    rw [hch, Lm_comb]; simp only [one_mul]; rfl
  have hw : (Real.sin Δ) • Lm c s σ (circ 1 (a + t)) = Real.sin (Δ - t) • va + Real.sin t • vb := by
    rw [e2]; ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;> field_simp
  have hk : Lm c s σ (circ r (a + t)) + o - ((1 - Real.sin t / S) • (Lm c s σ (circ r0 a) + o) + (Real.sin t / S) • (Lm c s σ (circ r0 (a + Δ)) + o))
      = (r / Real.sin Δ - r0 / S) • (Real.sin Δ • Lm c s σ (circ 1 (a + t))) := by
    rw [circ_smul r (a + t), circ_smul r0 a, circ_smul r0 (a + Δ), Lm_smul, Lm_smul, Lm_smul, e2]
    rw [← hva, ← hvb]
    have hS0 : S ≠ 0 := hS.ne'
    have hs0 : Real.sin Δ ≠ 0 := hsd.ne'
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> (rw [hSd'] at hS0 ⊢; field_simp; ring)
  rw [hk, nsq_smul, nsq_smul, Lm_nsq hcs hσ, nsq_circ']
  have hκ : (r / Real.sin Δ - r0 / S) ^ 2 * (Real.sin Δ ^ 2 * 1 ^ 2) = (r - r0 * (Real.sin Δ / S)) ^ 2 := by
    have hS0 : S ≠ 0 := hS.ne'
    field_simp
  rw [hκ]
  have hb : |r - r0 * (Real.sin Δ / S)| ≤ |r - r0| + r0 * Δ ^ 2 / 8 := by
    rw [abs_le]
    have := le_abs_self (r - r0); have := neg_abs_le (r - r0)
    have h3 : r0 * (1 - Real.sin Δ / S) ≤ r0 * (Δ ^ 2 / 8) := mul_le_mul_of_nonneg_left (by linarith) hr0.le
    have h4 : 0 ≤ r0 * (1 - Real.sin Δ / S) := mul_nonneg hr0.le (by linarith)
    constructor <;> nlinarith
  calc (r - r0 * (Real.sin Δ / S)) ^ 2 = |r - r0 * (Real.sin Δ / S)| ^ 2 := (sq_abs _).symm
    _ ≤ _ := by gcongr

end SigmaFourteen.PartH
