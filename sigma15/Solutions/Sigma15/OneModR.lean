import Solutions.Sigma15.OneInt
/-!
# The affine model of the cosine `xf` near a point and a distance, over the reals
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.OneArc
open SigmaFourteen Disks

theorem nsq_sub' (u v : PQ) : nsq (u - v) = nsq u - 2 * ip u v + nsq v := by simp only [nsq, ip, Prod.fst_sub, Prod.snd_sub]; ring
theorem ip_sq_le (u v : PQ) : ip u v ^ 2 ≤ nsq u * nsq v := by
  simp only [nsq, ip]; nlinarith [sq_nonneg (u.1 * v.2 - u.2 * v.1)]
theorem ip_abs_le (u v : PQ) : |ip u v| ≤ √(nsq u) * √(nsq v) := by
  rw [← Real.sqrt_mul (PartA1.nsq_nonneg _), ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (ip_sq_le u v)

/-- distance after a displacement: first order plus at most `ρ²/(2 (R₀ - ρ))` -/
theorem dist_exp {d η : PQ} {ρ : ℝ} (hη : √(nsq η) ≤ ρ) (hd : ρ < √(nsq d)) :
    0 ≤ √(nsq (d - η)) - √(nsq d) + ip d η / √(nsq d) ∧
      √(nsq (d - η)) - √(nsq d) + ip d η / √(nsq d) ≤ ρ ^ 2 / (2 * (√(nsq d) - ρ)) ∧ |√(nsq (d - η)) - √(nsq d)| ≤ ρ := by
  set A := √(nsq d) with hA
  have h0 : 0 ≤ ρ := (Real.sqrt_nonneg _).trans hη
  have hA0 : 0 < A := h0.trans_lt hd
  have hA2 : A ^ 2 = nsq d := Real.sq_sqrt (PartA1.nsq_nonneg _)
  set B := √(nsq (d - η)) with hB
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hB2 : B ^ 2 = A ^ 2 - 2 * ip d η + nsq η := by rw [hB, Real.sq_sqrt (PartA1.nsq_nonneg _), nsq_sub', hA2]
  have e0 := Real.sqrt_nonneg (nsq η)
  have e2 : √(nsq η) ^ 2 = nsq η := Real.sq_sqrt (PartA1.nsq_nonneg _)
  set p := ip d η / A with hp
  have hpA : ip d η = A * p := by rw [hp]; field_simp
  have p2 : p ^ 2 ≤ nsq η := by
    have := ip_sq_le d η
    rw [hpA, ← hA2, mul_pow] at this
    exact le_of_mul_le_mul_left this (by positivity)
  have e3 : nsq η ≤ ρ ^ 2 := by rw [← e2]; exact pow_le_pow_left₀ e0 hη 2
  have pa : |p| ≤ ρ := abs_le_of_sq_le_sq (p2.trans e3) h0
  have pb := abs_le.1 pa
  rw [hpA] at hB2
  have t1 : A - p ≤ B := le_of_sq_le_sq' (by nlinarith) hB0
  have hs : 0 < A - ρ := by linarith
  refine ⟨by linarith, ?_, ?_⟩
  · set σ := ρ ^ 2 / (2 * (A - ρ)) with hσ
    have s1 : σ * (2 * (A - ρ)) = ρ ^ 2 := by rw [hσ]; field_simp
    have s0 : 0 ≤ σ := by positivity
    have : B ≤ A - p + σ := by
      apply abs_le_of_sq_le_sq' _ (by linarith) |>.2
      nlinarith [mul_nonneg s0 (by linarith : 0 ≤ ρ - p), sq_nonneg σ]
    linarith
  · have q1 := ip_abs_le d η
    have e : √(nsq η) ≤ ρ := hη
    rw [abs_le]
    constructor
    · linarith
    · have : B ≤ A + ρ := abs_le_of_sq_le_sq' (by nlinarith) (by linarith) |>.2
      linarith
where
  le_of_sq_le_sq' {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b := (abs_le_of_sq_le_sq' h hb).2

/-- **The model.** `x₀ = xf rc l c`, `R₀ = |l - c|`; `α = a/(rc - a)`, `β = ρ/(R₀ - ρ)`, `v = 1/(R₀ - ρ)`. -/
theorem model_real {l c η : PQ} {rc a ε ρ x₀ V : ℝ} (ha : 0 ≤ a) (hrc : a < rc) (hε : |ε| ≤ a) (hη : √(nsq η) ≤ ρ) (hd : ρ < √(nsq (l - c)))
    (hx : x₀ = xf rc l c) (hx0 : 0 ≤ x₀)
    (hV : |(1 / √(nsq (l - c)) - x₀ / rc) * ε + (x₀ * ip (l - c) η / √(nsq (l - c)) - ip l η / rc) / √(nsq (l - c))| ≤ V) :
    |xf (rc + ε) l (c + η) - x₀ - ((1 / √(nsq (l - c)) - x₀ / rc) * ε + (x₀ * ip (l - c) η / √(nsq (l - c)) - ip l η / rc) / √(nsq (l - c)))| ≤
      V * (a / (rc - a) + ρ / (√(nsq (l - c)) - ρ) + 3 * (a / (rc - a) * (ρ / (√(nsq (l - c)) - ρ)))) +
      (a / (rc - a) * a * (1 / (√(nsq (l - c)) - ρ)) / 2 +
        x₀ * ((1 + a / (rc - a)) * (ρ / (√(nsq (l - c)) - ρ)) ^ 2 / 2 + a / (rc - a) * (ρ / (√(nsq (l - c)) - ρ)))) := by
  obtain ⟨s0, s1, s2⟩ := dist_exp hη hd
  have hρ : 0 ≤ ρ := (Real.sqrt_nonneg _).trans hη
  rw [show l - c - η = l - (c + η) by abel] at s0 s1 s2
  have hA2 : √(nsq (l - c)) ^ 2 = nsq (l - c) := Real.sq_sqrt (PartA1.nsq_nonneg _)
  set A := √(nsq (l - c)) with hA
  set B := √(nsq (l - (c + η))) with hB
  set p := ip (l - c) η / A with hp
  have hA0 : 0 < A := hρ.trans_lt hd
  have hAr : 0 < A - ρ := by linarith
  have hra : 0 < rc - a := by linarith
  have hr0 : 0 < rc := by linarith
  have eb := abs_le.1 hε
  have sb := abs_le.1 s2
  have hB0 : 0 < B := by linarith
  have hr : 0 < rc + ε := by linarith
  set L := (1 / A - x₀ / rc) * ε + (x₀ * ip (l - c) η / A - ip l η / rc) / A with hL
  have hP : x₀ * (2 * rc * A) = rc ^ 2 + nsq l - 2 * ip c l := by rw [hx, xf, ← hA]; field_simp
  have hx1 : xf (rc + ε) l (c + η) = ((rc + ε) ^ 2 + nsq l - 2 * ip (c + η) l) / (2 * (rc + ε) * B) := rfl
  have hip : ip (c + η) l = ip c l + ip l η := by simp only [ip, Prod.fst_add, Prod.snd_add]; ring
  set σ := B - A + p with hσ
  have hBe : B = A - p + σ := by rw [hσ]; ring
  have hLe : L * (rc * A) = rc * ε - x₀ * A * ε + x₀ * rc * p - ip l η := by
    rw [hL, show x₀ * ip (l - c) η / A = x₀ * p by rw [hp]; ring]; field_simp; ring
  have key : xf (rc + ε) l (c + η) - x₀ - L = L * ((rc * A - (rc + ε) * B) / ((rc + ε) * B)) + (ε ^ 2 / 2 - x₀ * (rc * σ + ε * (B - A))) / ((rc + ε) * B) := by
    have hn : (rc + ε) ^ 2 + nsq l - 2 * ip (c + η) l = x₀ * (2 * rc * A) + 2 * rc * ε + ε ^ 2 - 2 * ip l η := by rw [hP, hip]; ring
    rw [hx1, hn, div_sub' (by positivity), div_sub' (by positivity), ← mul_div_assoc, ← add_div, div_eq_div_iff (by positivity) (by positivity)]
    have : (x₀ * (2 * rc * A) + 2 * rc * ε + ε ^ 2 - 2 * ip l η - 2 * (rc + ε) * B * x₀ - 2 * (rc + ε) * B * L) =
        2 * (L * (rc * A - (rc + ε) * B) + (ε ^ 2 / 2 - x₀ * (rc * σ + ε * (B - A)))) := by
      have h1 : L * (rc * A - (rc + ε) * B) = L * (rc * A) - (rc + ε) * B * L := by ring
      rw [h1, hLe]
      have h2 : rc * σ = rc * (B - A) + rc * p := by rw [hσ]; ring
      rw [h2]; ring
    rw [this]; ring
  rw [key]
  set α := a / (rc - a) with hα
  set β := ρ / (A - ρ) with hβ
  have hv : 0 < 1 / (A - ρ) := by positivity
  set v := 1 / (A - ρ) with hvd
  have hα0 : 0 ≤ α := by positivity
  have hβ0 : 0 ≤ β := by positivity
  have hV0 : 0 ≤ V := (abs_nonneg _).trans hV
  set D := (rc - a) * (A - ρ) with hD
  have hD0 : 0 < D := by positivity
  have hDB : D ≤ (rc + ε) * B := mul_le_mul (by linarith) (by linarith) hAr.le hr.le
  have hE0 : 0 < (rc + ε) * B := by positivity
  have e1 : a = α * (rc - a) := by rw [hα]; field_simp
  have e2 : ρ = β * (A - ρ) := by rw [hβ]; field_simp
  have e3 : v * (A - ρ) = 1 := by rw [hvd]; field_simp
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    refine mul_le_mul hV ?_ (abs_nonneg _) hV0
    rw [abs_div, abs_of_pos hE0]
    have n1 : |rc * A - (rc + ε) * B| ≤ a * (A + ρ) + rc * ρ := by
      rw [show rc * A - (rc + ε) * B = -(ε * B) - rc * (B - A) by ring]
      refine (abs_sub _ _).trans ?_
      rw [abs_neg, abs_mul, abs_mul, abs_of_pos hB0, abs_of_pos hr0]
      exact add_le_add (mul_le_mul hε (by linarith) hB0.le ha) (mul_le_mul_of_nonneg_left s2 hr0.le)
    calc _ ≤ (a * (A + ρ) + rc * ρ) / D := div_le_div₀ (by positivity) n1 hD0 hDB
      _ = α + β + 3 * (α * β) := by
        rw [div_eq_iff hD0.ne', hα, hβ, hD]; field_simp; ring
  · rw [abs_div, abs_of_pos hE0]
    have n2 : |ε ^ 2 / 2 - x₀ * (rc * σ + ε * (B - A))| ≤ a ^ 2 / 2 + x₀ * (rc * (ρ ^ 2 / (2 * (A - ρ))) + a * ρ) := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_of_nonneg (by positivity)]; have := sq_le_sq' eb.1 eb.2; linarith
      · rw [abs_mul, abs_of_nonneg hx0]
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) hx0
        · rw [abs_of_nonneg (mul_nonneg hr0.le s0)]; exact mul_le_mul_of_nonneg_left s1 hr0.le
        · rw [abs_mul]; exact mul_le_mul hε s2 (abs_nonneg _) ha
    calc _ ≤ (a ^ 2 / 2 + x₀ * (rc * (ρ ^ 2 / (2 * (A - ρ))) + a * ρ)) / D := div_le_div₀ (by positivity) n2 hD0 hDB
      _ = _ := by rw [div_eq_iff hD0.ne', hα, hβ, hD, hvd]; field_simp; ring

/-! ### Directions -/
end SigmaFifteen.OneArc
