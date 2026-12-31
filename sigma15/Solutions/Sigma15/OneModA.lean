import Solutions.Sigma15.OneModR
import Solutions.Sigma15.OneMod
/-!
# Rounding in the affine model of the cosine
`K = 2^25`; `Rh` the distance `K |l - ŷ|`, `xs = 2^30 x₀`.
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
namespace SigmaFifteen.One
theorem p50_eq : p50 = 2 ^ 50 := rfl
theorem c256_eq : c256 = 256 * 33554432 := rfl
theorem c512_eq : c512 = 512 * 33554432 := rfl
theorem fl_le (a b : ℕ) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b := Nat.cast_div_le
theorem fl_ge (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ ((a / b : ℕ) : ℝ) + 1 := by
  rw [div_le_iff₀ (by exact_mod_cast hb), mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ a hb).le
theorem dist_cast (a b : ℕ) : (dist a b : ℝ) = |(a : ℝ) - b| := by
  unfold dist; split_ifs with h
  · rw [Nat.cast_sub h, abs_sub_comm, abs_of_nonneg (by have : (a : ℝ) ≤ b := by exact_mod_cast h
                                                        linarith)]
  · rw [Nat.cast_sub (by omega), abs_of_nonneg (by have : (b : ℝ) ≤ a := by exact_mod_cast (by omega : b ≤ a)
                                                   linarith)]

/-- the remainder of second order -/
theorem remQ_ok {C : Cel} {X V u rho : ℕ} {α v ρ aR x₀ V₀ : ℝ} (hα0 : 0 ≤ α) (hv0 : 0 ≤ v) (hρ0 : 0 ≤ ρ) (hx0 : 0 ≤ x₀) (hV0 : 0 ≤ V₀)
    (hα : 2 ^ 30 * α ≤ C.av) (hv : 2 ^ 25 * v ≤ u) (hρ : ρ ≤ rho / 2 ^ 25) (ha : aR = C.a / 2 ^ 25) (hx : 2 ^ 30 * x₀ ≤ X) (hV : 2 ^ 30 * V₀ ≤ V) :
    2 ^ 30 * (V₀ * (α + ρ * v + 3 * (α * (ρ * v))) + (α * aR * v / 2 + x₀ * ((1 + α) * (ρ * v) ^ 2 / 2 + α * (ρ * v)))) ≤ (remQ C X V u rho : ℕ) := by
  unfold remQ
  set ru := rho * u / 33554432 + 1 with hru
  set t2 := C.av * ru / 33554432 + 1 with ht2
  set t := (ru * ru / 2097152 + 1) * (1073741824 + 2 * C.av) / 1073741824 + 1 with ht
  set β := ρ * v with hβ
  have hβ0 : 0 ≤ β := by positivity
  have aR0 : 0 ≤ aR := by rw [ha]; positivity
  have r1 : 2 ^ 25 * β ≤ ru := by
    have := fl_ge (rho * u) 33554432 (by norm_num)
    push_cast at this
    rw [hru]; push_cast
    refine le_trans ?_ this
    rw [le_div_iff₀ (by norm_num)]
    have := mul_le_mul hρ hv (by positivity) (by positivity)
    rw [hβ]; rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)] at this; linarith
  have r2 : 2 ^ 30 * (α * β) ≤ t2 := by
    have := fl_ge (C.av * ru) 33554432 (by norm_num)
    push_cast at this
    rw [ht2]; push_cast
    refine le_trans ?_ this
    rw [le_div_iff₀ (by norm_num)]
    have := mul_le_mul hα r1 (by positivity) (by positivity)
    linarith
  have r3 : 2 ^ 30 * ((1 + α) * β ^ 2 / 2) ≤ t := by
    have h1 := fl_ge (ru * ru) 2097152 (by norm_num)
    have h2 := fl_ge ((ru * ru / 2097152 + 1) * (1073741824 + 2 * C.av)) 1073741824 (by norm_num)
    push_cast at h1 h2
    rw [ht]; push_cast
    refine le_trans ?_ h2
    rw [le_div_iff₀ (by norm_num)]
    have a1 : 2 ^ 29 * β ^ 2 ≤ ((ru * ru / 2097152 : ℕ) : ℝ) + 1 := by
      refine le_trans ?_ h1
      rw [le_div_iff₀ (by norm_num)]
      have := mul_le_mul r1 r1 (by positivity) (by positivity)
      nlinarith
    have a2 : 2 ^ 30 * (1 + α) ≤ 1073741824 + 2 * (C.av : ℝ) := by
      have : (0 : ℝ) ≤ C.av := by positivity
      linarith
    push_cast at a1
    have := mul_le_mul a1 a2 (by positivity) (by positivity)
    linarith
  have q1 := fl_ge ((C.av * C.a / 33554432 + 1) * u) 67108864 (by norm_num)
  have q1' := fl_ge (C.av * C.a) 33554432 (by norm_num)
  have q2 := fl_ge ((X + 1) * (t + t2)) 1073741824 (by norm_num)
  have q3 := fl_ge (V * (C.av + 32 * ru + 3 * t2)) 1073741824 (by norm_num)
  push_cast at q1 q1' q2 q3 ⊢
  have b1 : 2 ^ 30 * (α * aR * v / 2) ≤ (((C.av * C.a / 33554432 + 1) * u / 67108864 : ℕ) : ℝ) + 1 := by
    push_cast
    refine le_trans ?_ q1
    rw [le_div_iff₀ (by norm_num)]
    have a1 : 2 ^ 30 * (α * aR) ≤ ((C.av * C.a / 33554432 : ℕ) : ℝ) + 1 := by
      push_cast
      refine le_trans ?_ q1'
      rw [le_div_iff₀ (by norm_num), ha]
      have := mul_le_mul_of_nonneg_right hα (by positivity : (0 : ℝ) ≤ C.a)
      nlinarith
    push_cast at a1
    have := mul_le_mul a1 hv (by positivity) (by positivity)
    linarith
  have b2 : 2 ^ 30 * (x₀ * ((1 + α) * β ^ 2 / 2 + α * β)) ≤ (((X + 1) * (t + t2) / 1073741824 : ℕ) : ℝ) + 1 := by
    push_cast
    refine le_trans ?_ q2
    rw [le_div_iff₀ (by norm_num)]
    have := mul_le_mul (hx.trans (by linarith : (X : ℝ) ≤ X + 1)) (add_le_add r3 r2) (by positivity) (by positivity)
    linarith
  have b3 : 2 ^ 30 * (V₀ * (α + β + 3 * (α * β))) ≤ ((V * (C.av + 32 * ru + 3 * t2) / 1073741824 : ℕ) : ℝ) + 1 := by
    push_cast
    refine le_trans ?_ q3
    rw [le_div_iff₀ (by norm_num)]
    have := mul_le_mul hV (add_le_add (add_le_add hα (by linarith : 32 * (2 ^ 25 * β) ≤ 32 * (ru : ℝ))) (by linarith : 3 * (2 ^ 30 * (α * β)) ≤ 3 * (t2 : ℝ))) (by positivity) (by positivity)
    linarith
  push_cast at b1 b2 b3
  linarith

/-- What the program computes first, against the true values: `P = 2^50 (rc² + |l|² - 2 ŷ·l)`, `Rh = 2^25 R₀`, `x₀ = P / (2 rc Rh)`. -/
structure Parts (rc R X eX iR ir : ℕ) (Rh x₀ : ℝ) : Prop where
  x0 : 0 ≤ x₀
  Rlo : (R : ℝ) ≤ Rh + 1 / 4
  Rhi : Rh ≤ R + 5 / 4
  Rh0 : 28800000 ≤ Rh
  rc0 : 8 ≤ rc
  rc1 : rc ≤ 2 ^ 31
  ex : |(X : ℝ) - 2 ^ 30 * x₀| ≤ (eX : ℝ) - 1
  ex3 : 3 ≤ eX
  exX : 2 ^ 31 * x₀ ≤ eX * (R + 2)
  hiR : |(iR : ℝ) - 2 ^ 50 / Rh| ≤ 3
  hir : 2 ^ 50 / rc - 1 ≤ (ir : ℝ) ∧ (ir : ℝ) ≤ 2 ^ 50 / rc
  hirp : 2 ^ 19 ≤ ir

theorem parts {rc R P eX : ℕ} {Rh x₀ : ℝ} (hx : x₀ = P / (2 * rc * Rh)) (h1 : (R : ℝ) ≤ Rh + 1 / 4) (h2 : Rh ≤ R + 5 / 4) (h3 : 28800000 ≤ Rh)
    (h4 : 8 ≤ rc) (h5 : rc ≤ 2 ^ 31) (he : 3 + 2 * (P * 1073741824 / (2 * rc * R)) / R ≤ eX) :
    Parts rc R (P * 1073741824 / (2 * rc * R)) eX (p50 / R) (p50 / rc) Rh x₀ := by
  have R0 : (28799990 : ℝ) ≤ R := by linarith
  have Rp : 0 < R := by have : (0 : ℝ) < R := by linarith
                        exact_mod_cast this
  have rcp : (8 : ℝ) ≤ rc := by exact_mod_cast h4
  have hp : 0 < 2 * rc * R := by positivity
  set X := P * 1073741824 / (2 * rc * R) with hX
  have f1 := fl_le (P * 1073741824) (2 * rc * R)
  have f2 := fl_ge (P * 1073741824) (2 * rc * R) hp
  rw [← hX] at f1 f2
  have g2 := fl_ge (2 * X) R Rp
  have he' : (3 : ℝ) + ((2 * X / R : ℕ) : ℝ) ≤ eX := by exact_mod_cast he
  push_cast at f1 f2 g2 he'
  set Z : ℝ := P * 1073741824 / (2 * rc * R) with hZ
  have x0 : 0 ≤ x₀ := by rw [hx]; positivity
  have Rh0 : 0 < Rh := by linarith
  have e : 2 ^ 30 * x₀ * Rh = Z * R := by rw [hx, hZ]; field_simp; ring
  have Z0 : 0 ≤ Z := by positivity
  have d2 : 2 * (X : ℝ) / R ≤ eX - 2 := by linarith
  have d3 : 2 * (X : ℝ) ≤ (eX - 2) * R := by rwa [div_le_iff₀ (by linarith)] at d2
  have X0 : (0 : ℝ) ≤ X := by positivity
  have u1 : 2 ^ 30 * x₀ - X ≤ eX - 1 := by
    -- xs ≤ Z (1 + 1/(4 Rh))
    have : 2 ^ 30 * x₀ ≤ Z + Z / R := by
      have : 2 ^ 30 * x₀ * Rh ≤ (Z + Z / R) * Rh := by
        rw [e, add_mul]
        have : Z / R * Rh ≥ Z / R * (R - 1 / 4) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h' : Z / R * R = Z := by field_simp
        have : Z / R * (1 / 4) ≤ Z / R * (R / 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have w : Z / R * (R - 1 / 4) ≥ Z / 2 := by nlinarith
        have w2 : Z * R ≤ Z * (Rh + 1 / 4) := mul_le_mul_of_nonneg_left h1 Z0
        have w3 : Z / R * Rh ≥ Z / 4 := by linarith
        linarith
      exact le_of_mul_le_mul_right this Rh0
    have t : Z / R ≤ (X + 1) / R := by gcongr
    have t2 : (X + 1 : ℝ) / R ≤ eX - 2 := by
      have : (1 : ℝ) / R ≤ 1 / 2 := by gcongr; linarith
      have w : (X : ℝ) / R = 2 * X / R / 2 := by ring
      have w' : 0 ≤ 2 * (X : ℝ) / R := by positivity
      have w3 : (3 : ℝ) ≤ eX := by have : (0 : ℝ) ≤ ((2 * X / R : ℕ) : ℝ) := by positivity
                                   push_cast at this; linarith
      rw [add_div, w]
      have : ((2 * X / R : ℕ) : ℝ) ≥ 0 := by positivity
      have q : 2 * (X : ℝ) / R ≤ eX - 2 := d2
      linarith
    linarith
  have u2 : (X : ℝ) - 2 ^ 30 * x₀ ≤ eX - 1 := by
    have : X - 2 * (X : ℝ) / R ≤ 2 ^ 30 * x₀ := by
      have : (X - 2 * (X : ℝ) / R) * Rh ≤ 2 ^ 30 * x₀ * Rh := by
        rw [e]
        have a0 : (X - 2 * (X : ℝ) / R) = X * (1 - 2 / R) := by ring
        have a1 : 0 ≤ 1 - 2 / (R : ℝ) := by
          have : (2 : ℝ) / R ≤ 1 := by rw [div_le_one (by linarith)]; linarith
          linarith
        calc _ ≤ (X : ℝ) * (1 - 2 / R) * (R + 5 / 4) := by rw [a0]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = (X : ℝ) * ((1 - 2 / R) * (R + 5 / 4)) := by ring
          _ ≤ (X : ℝ) * R := by
            refine mul_le_mul_of_nonneg_left ?_ X0
            have : (1 - 2 / (R : ℝ)) * (R + 5 / 4) = R - 3 / 4 - 5 / 2 / R := by field_simp; ring
            rw [this]; have : 0 ≤ 5 / 2 / (R : ℝ) := by positivity
            linarith
          _ ≤ Z * R := by gcongr
      exact le_of_mul_le_mul_right this Rh0
    linarith
  have i1 := fl_le p50 R
  have i2 := fl_ge p50 R Rp
  have j1 := fl_le p50 rc
  have j2 := fl_ge p50 rc (by omega)
  have p : ((p50 : ℕ) : ℝ) = 2 ^ 50 := by norm_num [p50_eq]
  rw [p] at i1 i2 j1 j2
  have w3 : (3 : ℝ) ≤ eX := by have : (0 : ℝ) ≤ ((2 * X / R : ℕ) : ℝ) := by positivity
                               push_cast at this; linarith
  refine ⟨x0, h1, h2, h3, h4, h5, abs_le.2 ⟨by linarith, u2⟩, by exact_mod_cast w3, ?_, ?_, ⟨by linarith, j1⟩, ?_⟩
  · nlinarith
  · have k0 : (2 : ℝ) ^ 50 / R - 2 ^ 50 / Rh = 2 ^ 50 * (Rh - R) / (R * Rh) := by field_simp
    have k1 : (2 : ℝ) ^ 50 * (Rh - R) / (R * Rh) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : (28799990 : ℝ) * 28800000 ≤ R * Rh := mul_le_mul R0 h3 (by norm_num) (by positivity)
      nlinarith
    have k2 : -1 ≤ (2 : ℝ) ^ 50 * (Rh - R) / (R * Rh) := by
      rw [le_div_iff₀ (by positivity)]
      have : (28799990 : ℝ) * 28800000 ≤ R * Rh := mul_le_mul R0 h3 (by norm_num) (by positivity)
      nlinarith
    rw [abs_le]; constructor <;> linarith
  · rw [Nat.le_div_iff_mul_le (by omega), p50_eq]
    calc 2 ^ 19 * rc ≤ 2 ^ 19 * 2 ^ 31 := Nat.mul_le_mul_left _ h5
      _ = 2 ^ 50 := by norm_num

/-- the slope in the distance -/
theorem Parts.slope {rc R X eX iR ir : ℕ} {Rh x₀ : ℝ} (h : Parts rc R X eX iR ir Rh x₀) (hb : x₀ ≤ 1 + 2 ^ 53 / (rc * Rh)) :
    |((iR : ℝ) - ((X * ir / 1073741824 : ℕ) : ℝ)) - (2 ^ 50 / Rh - 2 ^ 50 * x₀ / rc)| ≤ ((8 + 3 * (eX * ir / 1073741824 + 1) : ℕ) : ℝ) := by
  have hrc : (8 : ℝ) ≤ rc := by exact_mod_cast h.rc0
  have hRh := h.Rh0
  have f1 := fl_le (X * ir) 1073741824
  have f2 := fl_ge (X * ir) 1073741824 (by norm_num)
  have f3 := fl_ge (eX * ir) 1073741824 (by norm_num)
  push_cast at f1 f2 f3 ⊢
  have hx := abs_le.1 h.ex
  have hi := abs_le.1 h.hiR
  have he : (3 : ℝ) ≤ eX := by exact_mod_cast h.ex3
  have hirp : (2 : ℝ) ^ 19 ≤ ir := by exact_mod_cast h.hirp
  obtain ⟨j1, j2⟩ := h.hir
  set E : ℝ := eX * ir / 1073741824 with hE
  -- X ir / 2^30 against 2^50 x₀ / rc
  have a1 : (X : ℝ) * ir / 1073741824 ≤ 2 ^ 50 * x₀ / rc + E := by
    have : (X : ℝ) * ir ≤ (2 ^ 30 * x₀ + eX) * ir := by gcongr; linarith
    have h2 : 2 ^ 30 * x₀ * ir ≤ 2 ^ 30 * x₀ * (2 ^ 50 / rc) := mul_le_mul_of_nonneg_left j2 (by have := h.x0; positivity)
    rw [div_le_iff₀ (by norm_num), add_mul, hE, div_mul_cancel₀ _ (by norm_num)]
    have : 2 ^ 50 * x₀ / rc * 1073741824 = 2 ^ 30 * x₀ * (2 ^ 50 / rc) := by ring
    linarith
  have a2 : 2 ^ 50 * x₀ / rc - E - x₀ ≤ (X : ℝ) * ir / 1073741824 := by
    have : (2 ^ 30 * x₀ - eX) * ir ≤ (X : ℝ) * ir := by gcongr; linarith
    have h2 : 2 ^ 30 * x₀ * (2 ^ 50 / rc - 1) ≤ 2 ^ 30 * x₀ * ir := mul_le_mul_of_nonneg_left j1 (by have := h.x0; positivity)
    rw [le_div_iff₀ (by norm_num), sub_mul, sub_mul, hE, div_mul_cancel₀ _ (by norm_num)]
    have : 2 ^ 50 * x₀ / rc * 1073741824 = 2 ^ 30 * x₀ * (2 ^ 50 / rc) := by ring
    linarith
  have a3 : x₀ ≤ 11 / 3 + 2 * E := by
    by_cases hc : 3 * 2 ^ 50 ≤ (rc : ℝ) * Rh
    · have : (2 : ℝ) ^ 53 / (rc * Rh) ≤ 8 / 3 := by rw [div_le_iff₀ (by positivity)]; linarith
      have : 0 ≤ E := by positivity
      linarith
    · push Not at hc
      have e1 := h.exX
      have rlo := h.Rlo
      set y : ℝ := 2 ^ 50 / rc with hy
      have rc1 : (rc : ℝ) ≤ 2 ^ 31 := by exact_mod_cast h.rc1
      have y1 : 2 ^ 19 ≤ y := by rw [hy, le_div_iff₀ (by positivity)]; linarith
      have e2 : Rh ≤ 3 * y := by
        rw [hy, ← mul_div_assoc, le_div_iff₀ (by positivity)]; linarith
      have e3 : (R : ℝ) + 2 ≤ 4 * ir := by linarith
      have e4 : (eX : ℝ) * (R + 2) ≤ eX * (4 * ir) := mul_le_mul_of_nonneg_left e3 (by linarith)
      have e5 : (eX : ℝ) * ir = E * 1073741824 := by rw [hE]; ring
      nlinarith
  rw [abs_le]
  constructor <;> linarith

set_option maxHeartbeats 1000000 in
/-- the error of the gradient (one direction `e`, scale `2^50`): `dE = K ⟨l - ŷ, e⟩`, `lE = K ⟨l, e⟩` -/
theorem Parts.grad {rc R X eX iR ir : ℕ} {Rh x₀ : ℝ} (h : Parts rc R X eX iR ir Rh x₀) (hb : x₀ ≤ 1 + 2 ^ 53 / (rc * Rh)) (hR : Rh ≤ rc + 2 ^ 27)
    {dI dE lE : ℝ} (h1 : |dE| ≤ 1.16 * Rh) (h2 : |lE| ≤ 1.16 * Rh + 1.35 * 2 ^ 25) (h3 : |dI - dE| ≤ 4) :
    |((X * iR / 1073741824 : ℕ) : ℝ) * dI - ir * lE - (2 ^ 50 * x₀ / Rh * dE - 2 ^ 50 / rc * lE)| ≤ (((1024 + eX * (ir + iR) / 4194304 : ℕ) : ℝ) - 2) * 2 ^ 25 := by
  have hrc : (8 : ℝ) ≤ rc := by exact_mod_cast h.rc0
  have hrc1 : (rc : ℝ) ≤ 2 ^ 31 := by exact_mod_cast h.rc1
  have hRh := h.Rh0
  have f1 := fl_le (X * iR) 1073741824
  have f2 := fl_ge (X * iR) 1073741824 (by norm_num)
  have f3 := fl_ge (eX * (ir + iR)) 4194304 (by norm_num)
  push_cast at f1 f2 f3 ⊢
  set A : ℝ := ((X * iR / 1073741824 : ℕ) : ℝ) with hA
  have hx := abs_le.1 h.ex
  have hi := abs_le.1 h.hiR
  have he : (3 : ℝ) ≤ eX := by exact_mod_cast h.ex3
  have hirp : (2 : ℝ) ^ 19 ≤ ir := by exact_mod_cast h.hirp
  obtain ⟨j1, j2⟩ := h.hir
  have x0 := h.x0
  have Rp : 0 < Rh := by linarith
  set y : ℝ := 2 ^ 50 / rc with hy
  set z : ℝ := 2 ^ 50 / Rh with hz
  have z0 : 0 ≤ z := by positivity
  have zR : z * Rh = 2 ^ 50 := by rw [hz]; field_simp
  have z1 : z ≤ 39100000 := by rw [hz, div_le_iff₀ Rp]; linarith
  have iR0 : (0 : ℝ) ≤ iR := by positivity
  have eAs : 2 ^ 50 * x₀ / Rh = x₀ * z := by rw [hz]; ring
  rw [eAs]
  set δ : ℝ := 1 + (eX * iR / 1073741824 + 3 * x₀) with hδ
  have dA : |A - x₀ * z| ≤ δ := by
    have b1 : (X : ℝ) * iR / 1073741824 ≤ x₀ * z + (eX * iR / 1073741824 + 3 * x₀) := by
      rw [div_le_iff₀ (by norm_num)]
      have : (X : ℝ) * iR ≤ (2 ^ 30 * x₀ + eX) * iR := by gcongr; linarith
      have t : x₀ * iR ≤ x₀ * (z + 3) := mul_le_mul_of_nonneg_left (by linarith) x0
      have : (eX * iR / 1073741824 : ℝ) * 1073741824 = eX * iR := by ring
      nlinarith
    have b2 : x₀ * z - (eX * iR / 1073741824 + 3 * x₀) ≤ (X : ℝ) * iR / 1073741824 := by
      rw [le_div_iff₀ (by norm_num)]
      have : (2 ^ 30 * x₀ - eX) * iR ≤ (X : ℝ) * iR := by gcongr; linarith
      have t : x₀ * (z - 3) ≤ x₀ * iR := mul_le_mul_of_nonneg_left (by linarith) x0
      have : (eX * iR / 1073741824 : ℝ) * 1073741824 = eX * iR := by ring
      nlinarith
    rw [abs_le, hδ]; constructor <;> linarith
  have δ0 : 0 ≤ δ := by rw [hδ]; positivity
  have hdI : |dI| ≤ 1.161 * Rh := by
    have := abs_sub_abs_le_abs_sub dI dE
    linarith
  have m1 : |(A - x₀ * z) * dI| ≤ δ * (1.161 * Rh) := by rw [abs_mul]; exact mul_le_mul dA hdI (abs_nonneg _) δ0
  have m2 : |x₀ * z * (dI - dE)| ≤ x₀ * z * 4 := by rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ x₀ * z)]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have m3 : |(ir - y) * lE| ≤ 1.16 * Rh + 1.35 * 2 ^ 25 := by
    rw [abs_mul]
    have : |(ir : ℝ) - y| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    calc _ ≤ 1 * |lE| := mul_le_mul_of_nonneg_right this (abs_nonneg _)
      _ ≤ _ := by linarith
  have tot : |A * dI - ir * lE - (x₀ * z * dE - y * lE)| ≤ δ * (1.161 * Rh) + x₀ * z * 4 + (1.16 * Rh + 1.35 * 2 ^ 25) := by
    rw [show A * dI - ir * lE - (x₀ * z * dE - y * lE) = (A - x₀ * z) * dI + x₀ * z * (dI - dE) - (ir - y) * lE by ring]
    exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add m1 m2)) m3)
  refine tot.trans ?_
  -- the part with `iR`
  have n1 : (eX : ℝ) * iR / 1073741824 * (1.161 * Rh) ≤ eX * 1300000 := by
    have : (iR : ℝ) * Rh ≤ 2 ^ 50 + 3 * Rh := by nlinarith
    have : (iR : ℝ) * Rh ≤ 1.01 * 2 ^ 50 := by linarith
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ eX * 1.161 / 1073741824)
    calc _ = (eX : ℝ) * 1.161 / 1073741824 * (iR * Rh) := by ring
      _ ≤ _ := this
      _ ≤ _ := by linarith
  set F : ℝ := eX * (ir + iR) / 4194304 with hF
  have F1 : (eX : ℝ) * ir / 4194304 ≤ F := by rw [hF]; gcongr; linarith
  rw [show δ * (1.161 * Rh) = 1.161 * Rh + eX * iR / 1073741824 * (1.161 * Rh) + 3.483 * (x₀ * Rh) by rw [hδ]; ring]
  by_cases hc : (2 : ℝ) ^ 25 / 10 ≤ rc
  · have F2 : (eX : ℝ) * 2 ^ 19 / 4194304 ≤ F := le_trans (by gcongr) F1
    have k1 : x₀ * Rh ≤ Rh + 2 ^ 53 / rc := by
      have := mul_le_mul_of_nonneg_right hb Rp.le
      rwa [add_mul, one_mul, show (2 : ℝ) ^ 53 / (rc * Rh) * Rh = 2 ^ 53 / rc by field_simp] at this
    have k2 : x₀ * z ≤ z + 2 ^ 53 / rc * 1.36 := by
      have a := mul_le_mul_of_nonneg_right hb z0
      have : (2 : ℝ) ^ 53 / (rc * Rh) * z ≤ 2 ^ 53 / rc * 1.36 := by
        rw [show (2 : ℝ) ^ 53 / (rc * Rh) * z = 2 ^ 53 / rc * (z / Rh) by field_simp]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_iff₀ Rp]; linarith
      linarith
    by_cases hd : (2 : ℝ) ^ 25 ≤ rc
    · have : (2 : ℝ) ^ 53 / rc ≤ 2 ^ 28 := by rw [div_le_iff₀ (by linarith)]; linarith
      linarith
    · push Not at hd
      have : (2 : ℝ) ^ 53 / rc ≤ 10 * 2 ^ 28 := by rw [div_le_iff₀ (by linarith)]; linarith
      linarith
  · push Not at hc
    have k0 := h.exX
    have rlo := h.Rlo
    have k1 : x₀ * 2 ^ 31 ≤ eX * (1.001 * Rh) := by
      have := mul_le_mul_of_nonneg_left (by linarith : (R : ℝ) + 2 ≤ 1.001 * Rh) (by linarith : (0 : ℝ) ≤ eX)
      linarith
    have k2 : x₀ * z ≤ eX * 530000 := by
      have := mul_le_mul_of_nonneg_right k1 z0
      have e : (eX : ℝ) * (1.001 * Rh) * z = eX * 1.001 * 2 ^ 50 := by rw [← zR]; ring
      rw [e] at this
      linarith
    have k3 : x₀ * Rh ≤ eX * 9400000 := by
      have hh : Rh ≤ 4.1 * 2 ^ 25 := by linarith
      have := mul_le_mul_of_nonneg_right k1 Rp.le
      have : (eX : ℝ) * (1.001 * Rh) * Rh ≤ eX * (1.001 * (4.1 * 2 ^ 25)) * (4.1 * 2 ^ 25) := by gcongr
      linarith
    have y1 : 10 * 2 ^ 25 ≤ y := by rw [hy, le_div_iff₀ (by positivity)]; linarith
    have F2 : (eX : ℝ) * (9 * 2 ^ 25) / 4194304 ≤ F := le_trans (by gcongr; linarith) F1
    linarith
end SigmaFifteen.One
