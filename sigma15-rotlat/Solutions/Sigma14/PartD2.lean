import Solutions.Sigma14.PartC2
import Solutions.Sigma14.PartC1
import Solutions.Sigma14.Chk
/-!
# A box of rotations: linear bounds of the bisector conditions

The points `circ r α` for `α` near `α₀` and `r` near `r₀` are `x₀ + u J x₀ + w x₀ + ν` with small `u`, `w` and tiny `ν`.
-/
set_option autoImplicit false
namespace SigmaFourteen.PartD
open MeasureTheory Set PartC2

noncomputable section

/-- `√3` times the rotation by a right angle -/
def Jv (x : PQ) : PQ := (-3 * x.2, x.1)

/-- the position `x` is `x₀ + u J x₀ + w x₀ + ν` -/
structure Dec (x0 : PQ) (u w δ : ℝ) (x : PQ) : Prop where
  ex : ∃ ν : PQ, x = (x0.1 + u * (Jv x0).1 + w * x0.1 + ν.1, x0.2 + u * (Jv x0).2 + w * x0.2 + ν.2) ∧ nsq ν ≤ δ ^ 2

lemma ip_abs_le {a b : PQ} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (ha : nsq a ≤ s ^ 2) (hb : nsq b ≤ t ^ 2) : |ip a b| ≤ s * t := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg hs ht)
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul ha hb (PartA1.nsq_nonneg _) (sq_nonneg _))
  simp only [nsq, ip]; nlinarith [sq_nonneg (a.1 * b.2 - a.2 * b.1)]

lemma nsq_dir' (v : ℝ) : nsq (dir v) = 1 + 3 * v ^ 2 := by simp [nsq, dir]

/-- the angle `φ` and the ratio `ρ` of the radii -/
lemma dec_circ {r0 r ρ α0 φ ε : ℝ} {x0 : PQ} (hr : r = ρ * r0) (hε : 0 ≤ ε) (hρ : 0 ≤ ρ) (h : nsq (circ r0 α0 - x0) ≤ ε ^ 2) :
    Dec x0 (ρ * Real.sin φ / √3) (ρ * Real.cos φ - 1) (ρ * ε) (circ r (α0 + φ)) := by
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have h30 : √3 ≠ (0 : ℝ) := by positivity
  have hcs := Real.sin_sq_add_cos_sq φ
  set d : PQ := circ r0 α0 - x0 with hd
  have d1 : r0 * Real.cos α0 = x0.1 + d.1 := by simp [hd, circ]
  have d2 : r0 * Real.sin α0 = √3 * (x0.2 + d.2) := by simp [hd, circ]; field_simp
  have hs : ρ * Real.sin φ / √3 * 3 = ρ * Real.sin φ * √3 := by rw [div_mul_eq_mul_div, div_eq_iff h30]; linear_combination (-(ρ * Real.sin φ)) * h3
  refine ⟨(ρ * (Real.cos φ * d.1 - √3 * Real.sin φ * d.2), ρ * (Real.sin φ * d.1 / √3 + Real.cos φ * d.2)), ?_, ?_⟩
  · ext
    · simp only [circ, Jv, Real.cos_add, hr]
      linear_combination (ρ * Real.cos φ) * d1 - (ρ * Real.sin φ) * d2 + x0.2 * hs
    · simp only [circ, Jv, Real.sin_add, hr]
      field_simp
      linear_combination (ρ * Real.cos φ) * d2 + (ρ * Real.sin φ) * d1
  · have e : nsq (ρ * (Real.cos φ * d.1 - √3 * Real.sin φ * d.2), ρ * (Real.sin φ * d.1 / √3 + Real.cos φ * d.2)) = ρ ^ 2 * nsq d := by
      simp only [nsq]
      field_simp
      have h5 : √3 ^ 3 = (3 : ℝ) * √3 := by rw [pow_succ, h3]
      have h4 : √3 ^ 4 = (9 : ℝ) := by rw [show √3 ^ 4 = (√3 ^ 2) ^ 2 by ring, h3]; norm_num
      ring_nf
      simp only [h3, h4, h5]
      linear_combination (ρ ^ 2 * 3 * (d.1 ^ 2 + 3 * d.2 ^ 2)) * hcs
    rw [e, mul_pow]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

section key
variable {x0 l y x : PQ} {u w δ m : ℝ}

/-- the exact expansion up to the rounding error -/
lemma key_err (h : Dec x0 u w δ x) (hδ : 0 ≤ δ) (hδ' : δ ≤ 2 ^ (-(33 : ℤ))) (hz : nsq (x + l) ≤ 4 ^ 2) (hy : nsq y ≤ 4 / 3) (hm : 0 ≤ m) (hm' : m ≤ 11 / 10) :
    |nsq (x + l) - 2 * m * ip y (x + l) - (nsq (x0 + l) - 2 * m * ip y (x0 + l) + 2 * u * (ip (x0 + l) (Jv x0) - m * ip y (Jv x0)) +
      2 * w * (ip (x0 + l) x0 - m * ip y x0) + nsq x0 * (3 * u ^ 2 + w ^ 2))| ≤ 2 ^ (-(29 : ℤ)) := by
  obtain ⟨ν, hx, hν⟩ := h.ex
  have e : nsq (x + l) - 2 * m * ip y (x + l) - (nsq (x0 + l) - 2 * m * ip y (x0 + l) + 2 * u * (ip (x0 + l) (Jv x0) - m * ip y (Jv x0)) +
      2 * w * (ip (x0 + l) x0 - m * ip y x0) + nsq x0 * (3 * u ^ 2 + w ^ 2)) = 2 * ip (x + l) ν - nsq ν - 2 * m * ip y ν := by
    rw [hx]; simp only [nsq, ip, Jv, Prod.fst_add, Prod.snd_add]; ring
  rw [e]
  have h1 := abs_le.1 (ip_abs_le (by norm_num) hδ hz hν)
  have h2 := abs_le.1 (ip_abs_le (a := y) (s := 6 / 5) (by norm_num) hδ (hy.trans (by norm_num)) hν)
  have h3 := PartA1.nsq_nonneg ν
  have h4 : δ ^ 2 ≤ δ := by nlinarith [show (2 : ℝ) ^ (-(33 : ℤ)) ≤ 1 by norm_num]
  have h5 : |m * ip y ν| ≤ 11 / 10 * (6 / 5 * δ) := by
    rw [abs_mul, abs_of_nonneg hm]; exact mul_le_mul hm' (abs_le.2 h2) (abs_nonneg _) (by norm_num)
  have h6 := abs_le.1 h5
  have h7 : (2 : ℝ) ^ (-(29 : ℤ)) = 16 * 2 ^ (-(33 : ℤ)) := by norm_num
  rw [h7, abs_le]
  constructor <;> nlinarith

variable {hu hw : ℝ}

lemma mul_abs_bound {u hu t : ℝ} (h : |u| ≤ hu) : |u * t| ≤ hu * |t| := by
  rw [abs_mul]; exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

/-- the bisector of the copy lies before the distance `m` on the ray -/
lemma near_real (h : Dec x0 u w δ x) (hδ : 0 ≤ δ) (hδ' : δ ≤ 2 ^ (-(33 : ℤ))) (hz : nsq (x + l) ≤ 4 ^ 2) (hy : nsq y ≤ 4 / 3) (hm : 0 ≤ m) (hm' : m ≤ 11 / 10)
    (h1 : |u| ≤ hu) (h2 : |w| ≤ hw)
    (hc : nsq (x0 + l) + 2 ^ (-(28 : ℤ)) + nsq x0 * (3 * hu ^ 2 + hw ^ 2) + 2 * (hu * |ip (x0 + l) (Jv x0) - m * ip y (Jv x0)| +
      hw * |ip (x0 + l) x0 - m * ip y x0|) ≤ 2 * m * ip y (x0 + l)) : nsq (x + l) + 2 ^ (-(29 : ℤ)) ≤ 2 * m * ip y (x + l) := by
  have k := abs_le.1 (key_err h hδ hδ' hz hy hm hm')
  have a1 := abs_le.1 (mul_abs_bound (t := ip (x0 + l) (Jv x0) - m * ip y (Jv x0)) h1)
  have a2 := abs_le.1 (mul_abs_bound (t := ip (x0 + l) x0 - m * ip y x0) h2)
  have q : nsq x0 * (3 * u ^ 2 + w ^ 2) ≤ nsq x0 * (3 * hu ^ 2 + hw ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ (PartA1.nsq_nonneg _)
    linarith [sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2, sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2]
  have e : (2 : ℝ) ^ (-(28 : ℤ)) = 2 * 2 ^ (-(29 : ℤ)) := by norm_num
  linarith

/-- the bisector of the copy lies beyond the distance `m` on the ray -/
lemma far_real (h : Dec x0 u w δ x) (hδ : 0 ≤ δ) (hδ' : δ ≤ 2 ^ (-(33 : ℤ))) (hz : nsq (x + l) ≤ 4 ^ 2) (hy : nsq y ≤ 4 / 3) (hm : 0 ≤ m) (hm' : m ≤ 11 / 10)
    (h1 : |u| ≤ hu) (h2 : |w| ≤ hw)
    (hc : 2 * m * ip y (x0 + l) + 2 ^ (-(28 : ℤ)) + 2 * (hu * |ip (x0 + l) (Jv x0) - m * ip y (Jv x0)| +
      hw * |ip (x0 + l) x0 - m * ip y x0|) ≤ nsq (x0 + l)) : 2 * m * ip y (x + l) + 2 ^ (-(29 : ℤ)) ≤ nsq (x + l) := by
  have k := abs_le.1 (key_err h hδ hδ' hz hy hm hm')
  have a1 := abs_le.1 (mul_abs_bound (t := ip (x0 + l) (Jv x0) - m * ip y (Jv x0)) h1)
  have a2 := abs_le.1 (mul_abs_bound (t := ip (x0 + l) x0 - m * ip y x0) h2)
  have q : 0 ≤ nsq x0 * (3 * u ^ 2 + w ^ 2) := mul_nonneg (PartA1.nsq_nonneg _) (by positivity)
  have e : (2 : ℝ) ^ (-(28 : ℤ)) = 2 * 2 ^ (-(29 : ℤ)) := by norm_num
  linarith

/-- a lower bound of the bisector distance from its value `m0` at the centre: `Lh` bounds the change of `ip y` -/
lemma mlow_real (h : Dec x0 u w δ x) (hδ : 0 ≤ δ) (hδ' : δ ≤ 2 ^ (-(33 : ℤ))) (hz : nsq (x + l) ≤ 4 ^ 2) (hy : nsq y ≤ 4 / 3)
    (h1 : |u| ≤ hu) (h2 : |w| ≤ hw) {m0 Δ : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 11 / 10) (hmm : m ≤ m0 - Δ)
    (hL : hu * |ip y (Jv x0)| + hw * |ip y x0| < ip y (x0 + l)) (h0 : 2 * m0 * ip y (x0 + l) ≤ nsq (x0 + l))
    (hc : 2 ^ (-(28 : ℤ)) + 2 * (hu * |ip (x0 + l) (Jv x0) - m0 * ip y (Jv x0)| + hw * |ip (x0 + l) x0 - m0 * ip y x0|) ≤
      Δ * (2 * (ip y (x0 + l) - (hu * |ip y (Jv x0)| + hw * |ip y x0|)))) : 2 * m * ip y (x + l) + 2 ^ (-(29 : ℤ)) ≤ nsq (x + l) := by
  have hu0 := (abs_nonneg u).trans h1
  have hw0 := (abs_nonneg w).trans h2
  refine far_real h hδ hδ' hz hy hm hm' h1 h2 ?_
  have hd : 0 ≤ m0 - m := by
    have : 0 ≤ Δ := by
      by_contra hn
      have := mul_neg_of_neg_of_pos (not_le.1 hn) (by linarith : 0 < 2 * (ip y (x0 + l) - (hu * |ip y (Jv x0)| + hw * |ip y x0|)))
      have : (0 : ℝ) < 2 ^ (-(28 : ℤ)) := by positivity
      have : 0 ≤ hu * |ip (x0 + l) (Jv x0) - m0 * ip y (Jv x0)| := by positivity
      have : 0 ≤ hw * |ip (x0 + l) x0 - m0 * ip y x0| := by positivity
      linarith
    linarith
  have t1 : |ip (x0 + l) (Jv x0) - m * ip y (Jv x0)| ≤ |ip (x0 + l) (Jv x0) - m0 * ip y (Jv x0)| + (m0 - m) * |ip y (Jv x0)| := by
    calc _ = |(ip (x0 + l) (Jv x0) - m0 * ip y (Jv x0)) + (m0 - m) * ip y (Jv x0)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg hd])
  have t2 : |ip (x0 + l) x0 - m * ip y x0| ≤ |ip (x0 + l) x0 - m0 * ip y x0| + (m0 - m) * |ip y x0| := by
    calc _ = |(ip (x0 + l) x0 - m0 * ip y x0) + (m0 - m) * ip y x0| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg hd])
  have s1 := mul_le_mul_of_nonneg_left t1 hu0
  have s2 := mul_le_mul_of_nonneg_left t2 hw0
  have s3 := mul_le_mul_of_nonneg_right (show Δ ≤ m0 - m by linarith)
    (by linarith : 0 ≤ 2 * (ip y (x0 + l) - (hu * |ip y (Jv x0)| + hw * |ip y x0|)))
  nlinarith

end key
end
end SigmaFourteen.PartD
