import Solutions.Sigma15.NumGeo4
/-!
# The polynomial of the checker against `G`, and the slope
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open SigmaFourteen Arcs Pol

theorem up_ge (a : ℕ) : (a : ℝ) / 2 ^ 28 ≤ up a := by
  rw [div_le_iff₀ (by norm_num)]
  have h := Nat.lt_div_mul_add (a := a) (b := 2 ^ 28) (by norm_num)
  have h2 : a ≤ up a * 2 ^ 28 := by simp only [up, add', shr']; rw [add_mul, one_mul]; exact h.le
  exact_mod_cast h2

section
variable {b : Box} {C : Cell} {idx : ℕ} {η : PQ} {x y : ℝ} {Px Py Pq : Pol} {rc rho : ℕ} {i j : ℤ}
/-- the error of the code, in real numbers -/
theorem Ctx.errA_ge (H : Ctx b C idx η x y Px Py Pq rc rho i j) (t : ℕ) {rp ρ a₁ a₂ Rp t' : ℝ} (h1 : rp = (rc + rho : ℝ) / 2 ^ 28) (h2 : ρ = rho / 2 ^ 28) (h3 : a₁ = b.a1 / 2 ^ 28)
    (h4 : a₂ = b.a2 / 2 ^ 28) (h5 : Rp = C.Rp / 2 ^ 28) (h6 : t' = t / 2 ^ 28) :
    rp * (2 * t' * a₂ + t' ^ 2 * (a₁ + a₂)) + ρ * (2 * a₂ + 2 * t' * (a₁ + a₂) + t' ^ 2 * (a₁ + a₂ + Rp)) + C.k0 * (1 / 2 ^ 28) + rp * Rp * t' ^ 3 ≤ (errA b C t : ℝ) / 2 ^ 28 := by
  have sc : ∀ m n : ℕ, (m : ℝ) / 2 ^ 28 * (n / 2 ^ 28) ≤ (up (m *' n) : ℝ) / 2 ^ 28 := fun m n => by
    have := up_ge (m *' n); rw [mul'] at this ⊢; push_cast at this
    rw [show (m : ℝ) / 2 ^ 28 * (n / 2 ^ 28) = (m * n / 2 ^ 28) / 2 ^ 28 by ring]; gcongr
  have e : errA b C t = up (2 *' C.rho *' b.a2) + C.k0 + up (t *' (up (2 *' C.rp *' b.a2) +' up (2 *' C.rho *' (b.a1 +' b.a2)) +'
      up (t *' (up (C.rp *' (b.a1 +' b.a2)) +' up (C.rho *' (b.a1 +' b.a2 +' C.Rp)) +' up (t *' (up (C.rp *' C.Rp))))))) := by simp only [errA, add']
  have q1 := sc (2 *' C.rho) b.a2
  have q2 := sc (2 *' C.rp) b.a2
  have q3 := sc (2 *' C.rho) (b.a1 +' b.a2)
  have q4 := sc C.rp (b.a1 +' b.a2)
  have q5 := sc C.rho (b.a1 +' b.a2 +' C.Rp)
  have q6 := sc C.rp C.Rp
  have q7 := sc t (up (C.rp *' C.Rp))
  have q8 := sc t (up (C.rp *' (b.a1 +' b.a2)) +' up (C.rho *' (b.a1 +' b.a2 +' C.Rp)) +' up (t *' (up (C.rp *' C.Rp))))
  have q9 := sc t (up (2 *' C.rp *' b.a2) +' up (2 *' C.rho *' (b.a1 +' b.a2)) +'
      up (t *' (up (C.rp *' (b.a1 +' b.a2)) +' up (C.rho *' (b.a1 +' b.a2 +' C.Rp)) +' up (t *' (up (C.rp *' C.Rp))))))
  rw [e]
  have ht : 0 ≤ t' := by rw [h6]; positivity
  have erp : (C.rp : ℝ) / 2 ^ 28 = rp := by rw [h1, H.rp]; push_cast; ring
  have erho : (C.rho : ℝ) / 2 ^ 28 = ρ := by rw [h2, H.crho]
  simp only [add', mul', Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_div, mul_div_assoc, erp, erho, ← h3, ← h4, ← h5, ← h6] at q1 q2 q3 q4 q5 q6 q7 q8 q9 ⊢
  generalize (up (2 * C.rho * b.a2) : ℝ) / 2 ^ 28 = u1 at *
  generalize (up (2 * C.rp * b.a2) : ℝ) / 2 ^ 28 = u2 at *
  generalize (up (2 * C.rho * (b.a1 + b.a2)) : ℝ) / 2 ^ 28 = u3 at *
  generalize (up (C.rp * (b.a1 + b.a2)) : ℝ) / 2 ^ 28 = u4 at *
  generalize (up (C.rho * (b.a1 + b.a2 + C.Rp)) : ℝ) / 2 ^ 28 = u5 at *
  generalize (up (t * up (C.rp * C.Rp)) : ℝ) / 2 ^ 28 = u7 at *
  have r7 : t' * (rp * Rp) ≤ u7 := (mul_le_mul_of_nonneg_left q6 ht).trans q7
  have r8 := (mul_le_mul_of_nonneg_left (add_le_add (add_le_add q4 q5) r7) ht).trans q8
  have r9 := (mul_le_mul_of_nonneg_left (add_le_add (add_le_add q2 q3) r8) ht).trans q9
  have k : (C.k0 : ℝ) * (1 / 2 ^ 28) = C.k0 / 2 ^ 28 := by ring
  rw [k]
  linarith

/-- **`G` at `a + θ`**: the packed polynomial is right up to `errA` and a small part of the error of the point. -/
theorem Ctx.approx_G (H : Ctx b C idx η x y Px Py Pq rc rho i j) {c s : ℤ} {α : ℝ} (hc : |c| ≤ 2 ^ 28) (hs : |s| ≤ 2 ^ 28)
    (hc' : |(c : ℝ) / 2 ^ 28 - Real.cos α| ≤ 1 / 2 ^ 28) (hs' : |(s : ℝ) / 2 ^ 28 - Real.sin α| ≤ 1 / 2 ^ 28) {Θ : Pol} {t : ℕ} (hθ : Θ.s2 = 0) (ht : Θ.n1 ≤ t) (ht2 : t ≤ 2 ^ 29)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    |gg (C.rr p) (Real.cos (α + Θ.ev x y (2 * p - 1) / 2 ^ 28)) (Real.sin (α + Θ.ev x y (2 * p - 1) / 2 ^ 28)) (2 * i + j) (√3 * j) (Px.ev x y (2 * p - 1) / 2 ^ 28) (Py.ev x y (2 * p - 1) / 2 ^ 28) -
      (pG rc rho (pT ((2 * i + j) * 2 ^ 28) (j * S3) (ptN idx) rc rho Px Py) Θ (pU ((2 * i + j) * 2 ^ 28) (j * S3) c s Px Py) (pV ((2 * i + j) * 2 ^ 28) (j * S3) c s Px Py)).ev x y (2 * p - 1) / 2 ^ 140| ≤
      (errA b C t : ℝ) / 2 ^ 28 + b.eY / 2 ^ 28 * (rho / 2 ^ 28) := by
  have hx := H.hx; have hy := H.hy
  have hz : |2 * p - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hp.1, hp.2]
  have hrr := H.rr p
  obtain ⟨g1, g2, g3⟩ := H.rrg hp
  set z := 2 * p - 1
  set r := C.rr p
  have hrz : (rc : ℝ) + rho * z = r * 2 ^ 28 := by rw [hrr]; ring
  have hr : 0 ≤ r := by linarith
  set U := pU ((2 * i + j) * 2 ^ 28) (j * S3) c s Px Py with hU
  set V := pV ((2 * i + j) * 2 ^ 28) (j * S3) c s Px Py with hV
  have M0 : (0 : ℤ) ≤ 2 ^ 28 := by norm_num
  -- the center
  set rp : ℝ := (rc + rho) / 2 ^ 28 with hrp
  set e : ℝ := b.eY / 2 ^ 28 with he
  have he0 : 0 ≤ e := by positivity
  have hrp0 : 0 ≤ rp := by positivity
  have hc1 : |(c : ℝ) / 2 ^ 28| ≤ 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 28), div_le_one (by norm_num)]; exact_mod_cast hc
  have hs1 : |(s : ℝ) / 2 ^ 28| ≤ 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 28), div_le_one (by norm_num)]; exact_mod_cast hs
  have hm := H.m_le
  rw [← hrp, ← he] at hm
  have hRp : (C.Rp : ℝ) / 2 ^ 28 = rp + 3.5 := by rw [H.Rp, hrp]; push_cast; norm_num [add_div]
  have hUev : ∀ x' y' z', U.ev x' y' z' = 2 ^ 56 * ((c : ℝ) / 2 ^ 28 * (2 * i + j - Px.ev x' y' z' / 2 ^ 28) + s / 2 ^ 28 * (((j * S3 : ℤ) : ℝ) / 2 ^ 28 - Py.ev x' y' z' / 2 ^ 28)) := fun x' y' z' => by
    rw [hU, pU_ev]; push_cast; ring
  have hVev : V.ev x y z = 2 ^ 56 * ((c : ℝ) / 2 ^ 28 * (((j * S3 : ℤ) : ℝ) / 2 ^ 28 - Py.ev x y z / 2 ^ 28) - s / 2 ^ 28 * (2 * i + j - Px.ev x y z / 2 ^ 28)) := by
    rw [hV, pV_ev]; push_cast; ring
  have hub : |U.ev x y z| / 2 ^ 56 ≤ rp + 3.5 + e + 1 / 2 ^ 28 * (2 * (rp + 3.5)) := by
    have h0 := H.lY z
    have a1 := tabU (by positivity) (by norm_num) h0 hc' hs' hs1 (B' := ((j * S3 : ℤ) : ℝ) / 2 ^ 28 - Py.ev x y z / 2 ^ 28) (J := |(j : ℝ)|) (by rw [sub_sub_sub_cancel_right]; exact J2)
    have a2 := cs2 (by norm_num) (by positivity) (show Real.cos α ^ 2 + Real.sin α ^ 2 ≤ 1 ^ 2 by rw [Real.cos_sq_add_sin_sq]; norm_num) h0
    rw [← hrp, ← he] at a1 a2
    have a3 := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 28)
    rw [hUev, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 56), mul_div_assoc, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ^ 56 ≠ 0)]
    have := abs_le.1 a1; have := abs_le.1 a2
    rw [abs_le]; constructor <;> linarith
  obtain ⟨β, β0, β1, hβ⟩ : ∃ β : ℤ, 0 ≤ β ∧ |U.b| ≤ 2 ^ 28 * (b.a1 : ℤ) + 2 ^ 28 * (b.a2 : ℤ) + β ∧ (β : ℝ) / 2 ^ 56 ≤ rp + 3.5 + e + 1 / 2 ^ 28 * (2 * (rp + 3.5)) := by
    rcases le_total |U.b| (2 ^ 28 * (b.a1 : ℤ) + 2 ^ 28 * (b.a2 : ℤ)) with h | h
    · exact ⟨0, le_rfl, by linarith, by rw [Int.cast_zero, zero_div]; positivity⟩
    · refine ⟨|U.b| - (2 ^ 28 * (b.a1 : ℤ) + 2 ^ 28 * (b.a2 : ℤ)), by linarith, by linarith, le_trans (div_le_div_of_nonneg_right ?_ (by norm_num)) hub⟩
      have b1 := lin_le hx hy hz U; have b2 := quad_le hx hy hz U
      have c1 : (U.s1 : ℝ) ≤ ((2 ^ 28 * (b.a1 : ℤ) : ℤ) : ℝ) := Int.cast_le.2 (pU_s1 M0 hc hs H.s1)
      have c2 : (U.s2 : ℝ) ≤ ((2 ^ 28 * (b.a2 : ℤ) : ℤ) : ℝ) := Int.cast_le.2 (pU_s2 M0 hc hs H.s2)
      have e1 : (U.b : ℝ) = U.ev x y z + -U.lin x y z + -U.quad x y z := by rw [ev_eq]; ring
      have := abs_add_three (U.ev x y z) (-U.lin x y z) (-U.quad x y z)
      rw [← e1, abs_neg, abs_neg] at this
      push_cast at c1 c2 ⊢; linarith
  have d := pG_ev (U := U) (V := V) (T := pT ((2 * i + j) * 2 ^ 28) (j * S3) (ptN idx) rc rho Px Py) hθ ht (rc := rc) (rho := rho) (by positivity) (pU_s1 M0 hc hs H.s1) (pU_s2 M0 hc hs H.s2)
    (pV_s1 M0 hc hs H.s1) (pV_s2 M0 hc hs H.s2) β0 β1 hx hy hz (by push_cast; rw [hrz]; positivity)
  -- the Taylor polynomial
  have hθt : |Θ.ev x y z / 2 ^ 28| ≤ (t : ℝ) / 2 ^ 28 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 28)]
    gcongr
    have a1 := lin_le hx hy hz Θ; have a2 := quad_le hx hy hz Θ
    have a3 : (|Θ.b| + Θ.s1 + Θ.s2 : ℤ) ≤ ((t : ℤ) : ℝ) := Int.cast_le.2 ht
    rw [ev_eq]; push_cast at a3
    exact (abs_add_three _ _ _).trans (by linarith)
  have ht2' : (t : ℝ) / 2 ^ 28 ≤ 2 := by
    have : (t : ℝ) ≤ 2 ^ 29 := by exact_mod_cast ht2
    rw [div_le_iff₀ (by norm_num)]; linarith
  have hY2 : |Py.ev x y z / 2 ^ 28| ≤ 1.22 := abs_le_of_sq_le_sq (by have := H.nY z; linarith [sq_nonneg (Px.ev x y z / 2 ^ 28)]) (by norm_num)
  have T := gg_taylor (r := r) (a := α) hr (by positivity) (by norm_num) (H.lY z) hc' hs' hc1 hs1 J2 hY2 hm hθt ht2'
  rw [← hrp, ← he] at T
  have hN : ((ptN idx : ℤ) : ℝ) = (2 * i + j) ^ 2 + (√3 * j) ^ 2 := by rw [H.N, mul_pow, sq3]; push_cast; ring
  -- the budget
  obtain ⟨K, k1, k2⟩ := H.k0
  have B := budget (r := r) (ρ := rho / 2 ^ 28) (rp := rp) (Rp := rp + 3.5) (a₁ := b.a1 / 2 ^ 28) (a₂ := b.a2 / 2 ^ 28) (e := e) (t := t / 2 ^ 28) (u := 1 / 2 ^ 28) (k0 := C.k0) (K := K)
    (Ub := β / 2 ^ 56) (J := |(j : ℝ)|) hr g2 (by positivity)
    (by have : (rho : ℝ) ≤ 2 ^ 27 := by exact_mod_cast H.rho2
        rw [div_le_iff₀ (by norm_num)]; linarith) (by rw [hrp]; gcongr; linarith [(Nat.cast_nonneg rc : (0 : ℝ) ≤ rc)]) rfl he0 H.e16 (by positivity) (by norm_num) (by norm_num)
    (by rw [← hRp]; exact k1) (by rw [k2]; push_cast; linarith) (by have := H.jle; rw [← hrp] at this; linarith) hβ
  have E := H.errA_ge t hrp rfl rfl rfl hRp.symm rfl
  have mono : r * (2 * ((t : ℝ) / 2 ^ 28) * (b.a2 / 2 ^ 28) + (t / 2 ^ 28) ^ 2 * (b.a1 / 2 ^ 28 + b.a2 / 2 ^ 28)) ≤ rp * (2 * (t / 2 ^ 28) * (b.a2 / 2 ^ 28) + (t / 2 ^ 28) ^ 2 * (b.a1 / 2 ^ 28 + b.a2 / 2 ^ 28)) := by
    gcongr
  have mM : r * (rp + 3.46421 + e) * ((t : ℝ) / 2 ^ 28) ^ 3 / 2 ≤ r * (rp + 3.5 + e) * (t / 2 ^ 28) ^ 3 / 2 := by gcongr; norm_num
  -- the dropped terms at the scale `2 ^ 140`
  set P := pG rc rho (pT ((2 * i + j) * 2 ^ 28) (j * S3) (ptN idx) rc rho Px Py) Θ U V
  have D : |P.ev x y z / 2 ^ 140 - (r ^ 2 + (2 * (i : ℝ) + j) ^ 2 + (√3 * j) ^ 2 - 2 * ((2 * i + j) * (Px.ev x y z / 2 ^ 28) + ((j * S3 : ℤ) : ℝ) / 2 ^ 28 * (Py.ev x y z / 2 ^ 28)) +
      2 * r * (((c : ℝ) / 2 ^ 28 * (2 * i + j - Px.ev x y z / 2 ^ 28) + s / 2 ^ 28 * (((j * S3 : ℤ) : ℝ) / 2 ^ 28 - Py.ev x y z / 2 ^ 28)) +
        Θ.ev x y z / 2 ^ 28 * ((c : ℝ) / 2 ^ 28 * (((j * S3 : ℤ) : ℝ) / 2 ^ 28 - Py.ev x y z / 2 ^ 28) - s / 2 ^ 28 * (2 * i + j - Px.ev x y z / 2 ^ 28)) -
        (Θ.ev x y z / 2 ^ 28) ^ 2 / 2 * ((c : ℝ) / 2 ^ 28 * (2 * i + j - Px.ev x y z / 2 ^ 28) + s / 2 ^ 28 * (((j * S3 : ℤ) : ℝ) / 2 ^ 28 - Py.ev x y z / 2 ^ 28))))| ≤
      r * (2 * ((t : ℝ) / 2 ^ 28) * (b.a2 / 2 ^ 28) + (t / 2 ^ 28) ^ 2 * (b.a1 / 2 ^ 28 + b.a2 / 2 ^ 28)) +
        rho / 2 ^ 28 * (2 * (b.a2 / 2 ^ 28) + 2 * (t / 2 ^ 28) * (b.a1 / 2 ^ 28 + b.a2 / 2 ^ 28) + (t / 2 ^ 28) ^ 2 * (b.a1 / 2 ^ 28 + b.a2 / 2 ^ 28 + (β : ℝ) / 2 ^ 56)) := by
    have d' := div_le_div_of_nonneg_right d (by norm_num : (0 : ℝ) ≤ 2 ^ 140)
    rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 140), ← abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 140)] at d'
    rw [pT_ev, hUev, hVev, hN] at d'
    push_cast at d'
    rw [hrz] at d'
    refine le_of_eq_of_le (congrArg abs ?_) (d'.trans_eq ?_)
    · push_cast; ring
    · clear * -
      ring
  rw [abs_sub_comm] at D
  refine (abs_sub_le _ _ _).trans ((add_le_add T D).trans ?_)
  linarith

/-- the coefficients stay below `2 ^ 157` -/
theorem Ctx.n1_G (H : Ctx b C idx η x y Px Py Pq rc rho i j) {c s : ℤ} (hc : |c| ≤ 2 ^ 28) (hs : |s| ≤ 2 ^ 28) {Θ : Pol} {t : ℕ} (ht : Θ.n1 ≤ t) (ht2 : t ≤ 2 ^ 29) :
    (pG rc rho (pT ((2 * i + j) * 2 ^ 28) (j * S3) (ptN idx) rc rho Px Py) Θ (pU ((2 * i + j) * 2 ^ 28) (j * S3) c s Px Py) (pV ((2 * i + j) * 2 ^ 28) (j * S3) c s Px Py)).n1 < 2 ^ 157 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H.size
  have M0 : (0 : ℤ) ≤ 2 ^ 28 := by norm_num
  have hR : |(rc : ℤ)| + |(rho : ℤ)| ≤ 60 * 2 ^ 28 := by rw [Nat.abs_cast, Nat.abs_cast]; exact_mod_cast H.rc2
  have ht' : (t : ℤ) ≤ 2 ^ 29 := by exact_mod_cast ht2
  refine (pG_n1 (ht.trans ht') (pU_n1 M0 hc hs h1) (pV_n1 M0 hc hs h1) (pT_n1 hR h2 h3 h4 h5) hR).trans_lt ?_
  rw [Nat.abs_cast]
  have : (2 : ℤ) ^ 140 * (ptN idx : ℤ) ≤ 2 ^ 140 * 3884 := mul_le_mul_of_nonneg_left h6 (by norm_num)
  norm_num at this ⊢; linarith
theorem Ctx.n1_V (H : Ctx b C idx η x y Px Py Pq rc rho i j) {c s : ℤ} (hc : |c| ≤ 2 ^ 28) (hs : |s| ≤ 2 ^ 28) : (pV ((2 * i + j) * 2 ^ 28) (j * S3) c s Px Py).n1 < 2 ^ 157 :=
  (pV_n1 (by norm_num) hc hs H.size.1).trans_lt (by norm_num)

/-- **The slope at the table angle** -/
theorem Ctx.approx_V (H : Ctx b C idx η x y Px Py Pq rc rho i j) {c s : ℤ} {α : ℝ} (hc : |c| ≤ 2 ^ 28) (hs : |s| ≤ 2 ^ 28)
    (hc' : |(c : ℝ) / 2 ^ 28 - Real.cos α| ≤ 1 / 2 ^ 28) (hs' : |(s : ℝ) / 2 ^ 28 - Real.sin α| ≤ 1 / 2 ^ 28) :
    |VV α (ptL idx) η - (pV ((2 * i + j) * 2 ^ 28) (j * S3) c s Px Py).b / 2 ^ 56| ≤ ((b.a1 : ℝ) + b.a2 + b.eY + C.k0 - 2) / 2 ^ 28 := by
  have hx := H.hx; have hy := H.hy
  have z1 : |(0 : ℝ)| ≤ 1 := by simp
  have hm := H.m_le
  set V := pV ((2 * i + j) * 2 ^ 28) (j * S3) c s Px Py with hV
  have hc1 : |(c : ℝ) / 2 ^ 28| ≤ 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 28), div_le_one (by norm_num)]; exact_mod_cast hc
  have a1 := geo_tabV (by positivity) (by norm_num) (H.lY 0) hc' hs' hc1 (B' := ((j * S3 : ℤ) : ℝ) / 2 ^ 28 - Py.ev x y 0 / 2 ^ 28) (J := |(j : ℝ)|) (by rw [sub_sub_sub_cancel_right]; exact J2)
  have a1 := a1.trans (mul_le_mul_of_nonneg_left hm (by norm_num))
  have a2 := cs2 (by norm_num) (by positivity) (show Real.cos α ^ 2 + (-Real.sin α) ^ 2 ≤ 1 ^ 2 by rw [neg_sq, Real.cos_sq_add_sin_sq]; norm_num) ((add_comm _ _).trans_le (H.ptY 0))
  have a3 : |V.ev x y 0 / 2 ^ 56 - V.b / 2 ^ 56| ≤ (b.a1 + b.a2 : ℝ) / 2 ^ 28 := by
    have b1 := lin_le hx hy z1 V; have b2 := quad_le hx hy z1 V
    have c1 : (V.s1 : ℝ) ≤ ((2 ^ 28 * (b.a1 : ℤ) : ℤ) : ℝ) := Int.cast_le.2 (pV_s1 (by norm_num) hc hs H.s1)
    have c2 : (V.s2 : ℝ) ≤ ((2 ^ 28 * (b.a2 : ℤ) : ℤ) : ℝ) := Int.cast_le.2 (pV_s2 (by norm_num) hc hs H.s2)
    push_cast at c1 c2
    rw [← sub_div, ev_eq, show (V.b : ℝ) + V.lin x y 0 + V.quad x y 0 - V.b = V.lin x y 0 + V.quad x y 0 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 56),
      div_le_div_iff₀ (by norm_num) (by norm_num)]
    have := abs_add_le (V.lin x y 0) (V.quad x y 0)
    norm_num at *; linarith
  have hVev : V.ev x y 0 / 2 ^ 56 = ((c : ℝ) / 2 ^ 28 * (((j * S3 : ℤ) : ℝ) / 2 ^ 28 - Py.ev x y 0 / 2 ^ 28) - s / 2 ^ 28 * (2 * i + j - Px.ev x y 0 / 2 ^ 28)) := by
    rw [hV, pV_ev]; push_cast; ring
  rw [hVev] at a3
  obtain ⟨K, k1, k2⟩ := H.k0
  have hRp : (C.Rp : ℝ) / 2 ^ 28 = (rc + rho : ℝ) / 2 ^ 28 + 3.5 := by rw [H.Rp]; push_cast; norm_num [add_div]
  have k3 : 1 / 2 ^ 28 * (2 * ((rc + rho : ℝ) / 2 ^ 28 + 3.5)) ≤ ((C.k0 : ℝ) - 2) / 2 ^ 28 := by
    rw [← hRp, one_div_mul_eq_div]
    have : (C.k0 : ℝ) = 8 * K * K + 4 * K * (K + 2) + 16 := by rw [k2]; push_cast; ring
    have : (0 : ℝ) ≤ K := by positivity
    gcongr; nlinarith
  have h1 : VV α (ptL idx) η = Real.cos α * (√3 * j - √3 * η.2) - Real.sin α * (2 * i + j - η.1) := by rw [VV_eq, H.l]
  have e : ((b.a1 : ℝ) + b.a2 + b.eY + C.k0 - 2) / 2 ^ 28 = (b.a1 + b.a2 : ℝ) / 2 ^ 28 + b.eY / 2 ^ 28 + ((C.k0 : ℝ) - 2) / 2 ^ 28 := by ring
  rw [e, h1]
  have := abs_le.1 a1; have := abs_le.1 a2; have := abs_le.1 a3
  rw [abs_le]; constructor <;> linarith
end
end SigmaFifteen.Num
