import Solutions.Sigma14.PartD4
/-!
# The half-plane leaf, I: the area of a part of a cone, and the average of a clamped linear function
-/
set_option autoImplicit false
namespace SigmaFourteen.PartD
open MeasureTheory Set PartC2 Check

noncomputable section

/-- a number clamped to `[0, 1]` -/
def cl (t : ℝ) : ℝ := min 1 (max 0 t)
lemma cl_nonneg (t : ℝ) : 0 ≤ cl t := le_min zero_le_one (le_max_left _ _)
lemma cl_le_one (t : ℝ) : cl t ≤ 1 := min_le_left _ _
lemma cl_le_max (t : ℝ) : cl t ≤ max 0 t := min_le_right _ _
lemma cl_mono {s t : ℝ} (h : s ≤ t) : cl s ≤ cl t := min_le_min_left _ (max_le_max_left _ h)
lemma cl_of_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : cl t = t := by rw [cl, max_eq_right h0, min_eq_right h1]
lemma continuous_cl : Continuous cl := by unfold cl; fun_prop

/-- the integral of the positive part of `q (τ - τ₀)` -/
lemma int_pos_part {q a b τ0 : ℝ} (hq : 0 ≤ q) (hab : a ≤ b) (h0 : τ0 ≤ b) : ∫ τ in a..b, max 0 (q * (τ - τ0)) ≤ q * (b - τ0) ^ 2 / 2 := by
  have hc : Continuous fun τ : ℝ => max 0 (q * (τ - τ0)) := by fun_prop
  have lin : ∀ s t : ℝ, ∫ τ in s..t, q * (τ - τ0) = q * ((t - τ0) ^ 2 - (s - τ0) ^ 2) / 2 := fun s t => by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (by simp) (by simp), integral_id, intervalIntegral.integral_const,
      smul_eq_mul]; ring
  have right : ∀ s, τ0 ≤ s → s ≤ b → ∫ τ in s..b, max 0 (q * (τ - τ0)) = q * ((b - τ0) ^ 2 - (s - τ0) ^ 2) / 2 := fun s hs hsb => by
    rw [← lin]
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le hsb] at hτ
    exact max_eq_right (mul_nonneg hq (by linarith [hτ.1]))
  rcases le_total τ0 a with h | h
  · rw [right a h hab]; nlinarith [mul_nonneg hq (sq_nonneg (a - τ0))]
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable a τ0) (hc.intervalIntegrable τ0 b), right τ0 le_rfl h0]
    have : ∫ τ in a..τ0, max 0 (q * (τ - τ0)) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]; · simp
      intro τ hτ
      rw [uIcc_of_le h] at hτ
      exact max_eq_left (mul_nonpos_of_nonneg_of_nonpos hq (by linarith [hτ.2]))
    rw [this]; simp

variable {A Bb C X : ℝ}

lemma clInt_corner (hA : 0 < A) (hB : 0 < Bb) (hX : A + Bb + C ≤ X) (h0 : 0 ≤ X) :
    ∫ τ in (-1 : ℝ)..1, cl ((C + A * τ + Bb) / (2 * Bb)) ≤ 2 * (X ^ 2 / (8 * A * Bb)) := by
  have h : ∀ τ, cl ((C + A * τ + Bb) / (2 * Bb)) ≤ max 0 (A / (2 * Bb) * (τ - (1 - X / A))) := fun τ => by
    refine (cl_le_max _).trans (max_le_max_left _ ?_)
    rw [div_le_iff₀ (by positivity)]
    have : A / (2 * Bb) * (τ - (1 - X / A)) * (2 * Bb) = A * τ - A + X := by field_simp; ring
    rw [this]; linarith
  calc _ ≤ ∫ τ in (-1 : ℝ)..1, max 0 (A / (2 * Bb) * (τ - (1 - X / A))) := by
        refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ fun τ _ => h τ
        · exact (continuous_cl.comp (by fun_prop)).intervalIntegrable _ _
        · exact Continuous.intervalIntegrable (by fun_prop) _ _
    _ ≤ _ := int_pos_part (by positivity) (by norm_num) (by have : 0 ≤ X / A := by positivity
                                                            linarith)
    _ = _ := by field_simp; ring

lemma clInt_mid1 (hA : 0 < A) (hB : 0 < Bb) (hX : A + Bb + C ≤ X) (h0 : 2 * Bb ≤ X) :
    ∫ τ in (-1 : ℝ)..1, cl ((C + A * τ + Bb) / (2 * Bb)) ≤ 2 * ((X - Bb) / (2 * A)) := by
  have ci : ∀ a b, IntervalIntegrable (fun τ => cl ((C + A * τ + Bb) / (2 * Bb))) volume a b :=
    fun a b => (continuous_cl.comp (by fun_prop)).intervalIntegrable _ _
  have one : ∀ a b : ℝ, a ≤ b → ∫ τ in a..b, cl ((C + A * τ + Bb) / (2 * Bb)) ≤ b - a := fun a b hab => by
    calc _ ≤ ∫ _ in a..b, (1 : ℝ) := intervalIntegral.integral_mono_on hab (ci _ _) (by simp) fun _ _ => cl_le_one _
      _ = _ := by simp
  have e : 2 * ((X - Bb) / (2 * A)) = (X - Bb) / A := by field_simp
  rw [e]
  set τ1 := 1 - (X - 2 * Bb) / A with h1
  have hd : 0 ≤ (X - 2 * Bb) / A := div_nonneg (by linarith) hA.le
  rcases le_total τ1 (-1) with h | h
  · refine (one _ _ (by norm_num)).trans ?_
    have : 2 ≤ (X - 2 * Bb) / A := by linarith
    have : (X - 2 * Bb) / A ≤ (X - Bb) / A := by gcongr; linarith
    linarith
  · rw [← intervalIntegral.integral_add_adjacent_intervals (ci (-1) τ1) (ci τ1 1)]
    have p2 := one τ1 1 (by linarith)
    have p1 : ∫ τ in (-1 : ℝ)..τ1, cl ((C + A * τ + Bb) / (2 * Bb)) ≤ A / (2 * Bb) * (τ1 - (1 - X / A)) ^ 2 / 2 := by
      refine le_trans ?_ (int_pos_part (by positivity) h ?_)
      · refine intervalIntegral.integral_mono_on h (ci _ _) (Continuous.intervalIntegrable (by fun_prop) _ _) fun τ _ => ?_
        refine (cl_le_max _).trans (max_le_max_left _ ?_)
        rw [div_le_iff₀ (by positivity)]
        have : A / (2 * Bb) * (τ - (1 - X / A)) * (2 * Bb) = A * τ - A + X := by field_simp; ring
        rw [this]; linarith
      · rw [h1]; have : (X - 2 * Bb) / A ≤ X / A := by gcongr; linarith
        linarith
    have e2 : A / (2 * Bb) * (τ1 - (1 - X / A)) ^ 2 / 2 = Bb / A := by rw [h1]; field_simp; ring
    have e3 : (X - Bb) / A = Bb / A + (1 - τ1) := by rw [h1]; field_simp; ring
    rw [e2] at p1; rw [e3]; linarith

lemma clInt_mid2 (hA : 0 < A) (hB : 0 < Bb) (hX : A + Bb + C ≤ X) (h0 : 2 * A ≤ X) :
    ∫ τ in (-1 : ℝ)..1, cl ((C + A * τ + Bb) / (2 * Bb)) ≤ 2 * ((X - A) / (2 * Bb)) := by
  calc _ ≤ ∫ τ in (-1 : ℝ)..1, (A / (2 * Bb) * τ + (X - A) / (2 * Bb)) := by
        refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ fun τ hτ => ?_
        · exact (continuous_cl.comp (by fun_prop)).intervalIntegrable _ _
        · exact Continuous.intervalIntegrable (by fun_prop) _ _
        · have e : A / (2 * Bb) * τ + (X - A) / (2 * Bb) = (X - A + A * τ) / (2 * Bb) := by ring
          rw [e]
          refine (cl_le_max _).trans (max_le ?_ ?_)
          · exact div_nonneg (by nlinarith [hτ.1]) (by positivity)
          · exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by
        rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (by simp), intervalIntegral.integral_const_mul,
          integral_id, intervalIntegral.integral_const, smul_eq_mul]; ring

lemma clInt_one : ∫ τ in (-1 : ℝ)..1, cl ((C + A * τ + Bb) / (2 * Bb)) ≤ 2 := by
  calc _ ≤ ∫ _ in (-1 : ℝ)..1, (1 : ℝ) := intervalIntegral.integral_mono_on (by norm_num)
        ((continuous_cl.comp (by fun_prop)).intervalIntegrable _ _) (by simp) fun _ _ => cl_le_one _
    _ = _ := by simp; norm_num

/-! ### Parts of a cone -/

lemma ZOK_sub {v1 v2 w1 w2 z1 z2 zm : ℝ} (hv : v1 < v2) (h1 : v1 ≤ w1) (h2 : w1 ≤ w2) (h3 : w2 ≤ v2) (hz : ZOK v1 v2 z1 z2)
    (m1 : z1 ≤ zm) (m2 : z2 ≤ zm) : ZOK w1 w2 zm zm := by
  have hp : 0 < zm := hz.1.trans_le m1
  refine ⟨hp, hp, fun a b ha hb hc => ⟨ha, hb, ?_⟩⟩
  have hd : 0 < v2 - v1 := by linarith
  set β := (a * (w1 - v1) + b * (w2 - v1)) / (v2 - v1) with hβ
  set α := (a * (v2 - w1) + b * (v2 - w2)) / (v2 - v1) with hα
  have e : L w1 w2 (a, b) = L v1 v2 (α, β) := by
    rw [L_apply, L_apply]; ext
    · simp only [hα, hβ]; field_simp; ring
    · simp only [hα, hβ]; field_simp; ring
  have ab : α + β = a + b := by simp only [hα, hβ]; field_simp; ring
  have a0 : 0 ≤ α := div_nonneg (add_nonneg (mul_nonneg ha (by linarith)) (mul_nonneg hb (by linarith))) hd.le
  have b0 : 0 ≤ β := div_nonneg (add_nonneg (mul_nonneg ha (by linarith)) (mul_nonneg hb (by linarith))) hd.le
  rw [e] at hc
  have hs := (sc_iff hz.1 hz.2.1 _ _).1 (hz.2.2 α β a0 b0 hc).2.2
  have t1 : α / zm ≤ α / z1 := div_le_div_of_nonneg_left a0 hz.1 m1
  have t2 : β / zm ≤ β / z2 := div_le_div_of_nonneg_left b0 hz.2.1 m2
  have : (α + β) / zm ≤ 1 := by rw [add_div]; linarith
  rw [ab, div_le_one hp] at this
  simp only; nlinarith

/-- area bound for a part of the cone -/
lemma sup_area {D : Set PQ} {v1 v2 w1 w2 z1 z2 zm r : ℝ} (v0 : 0 ≤ v1) (hv : v1 < v2) (v3 : v2 ≤ 1 / 3) (h1 : v1 ≤ w1) (h2 : w1 < w2) (h3 : w2 ≤ v2)
    (hz : ZOK v1 v2 z1 z2) (m1 : z1 ≤ zm) (m2 : z2 ≤ zm) (r0 : 0 ≤ r) (hr : r ^ 2 * nsq (dir v2) ≤ 1) :
    volume.real (KD D ∩ Cone w1 w2) ≤ (w2 - w1) / 2 * (zm ^ 2 - r ^ 2) := by
  have hz' := ZOK_sub hv h1 h2.le h3 hz m1 m2
  have key : ∀ w, v1 ≤ w → w ≤ v2 → ∃ k, 0 < k ∧ k ^ 2 * nsq (dir w) = 1 ∧ r ≤ k := by
    intro w hw1 hw2
    have hn : 1 ≤ nsq (dir w) := by rw [nsq_dir']; nlinarith [sq_nonneg w]
    have hs : 0 < √(nsq (dir w)) := Real.sqrt_pos.2 (by linarith)
    have e : (1 / √(nsq (dir w))) ^ 2 * nsq (dir w) = 1 := by rw [div_pow, Real.sq_sqrt (by linarith)]; field_simp
    refine ⟨_, by positivity, e, le_of_sq_le_sq ?_ (by positivity)⟩
    refine le_of_mul_le_mul_right (a := nsq (dir w)) ?_ (by linarith)
    rw [e]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg r)) hr
    rw [nsq_dir', nsq_dir']; nlinarith
  obtain ⟨k1, p1, e1, q1⟩ := key w1 h1 (by linarith)
  obtain ⟨k2, p2, e2, q2⟩ := key w2 (by linarith) h3
  have le : ∀ w k, v1 ≤ w → w ≤ v2 → 0 < k → k ^ 2 * nsq (dir w) = 1 → k ≤ zm := by
    intro w k hw1 hw2 hk e
    have hz2 := ZOK_sub hv hw1 le_rfl hw2 hz m1 m2
    have hc := unit_core (v0.trans hw1) (hw2.trans v3) hk e
    have := (hz2.2.2 k 0 hk.le le_rfl (by rw [L_apply]; simpa using hc)).2.2
    simp only [zero_mul, add_zero] at this
    exact le_of_mul_le_mul_right this hz2.1
  refine (cellK_unit h2 hz' e1 e2 p1 p2 (le _ _ h1 (by linarith) p1 e1) (le _ _ (by linarith) h3 p2 e2)).trans ?_
  have : r * r ≤ k1 * k2 := mul_le_mul q1 q2 r0 p1.le
  have hw : 0 ≤ w2 - w1 := by linarith
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **The half-plane bound for one position**: only the directions with `C₁ (1 - t) + C₂ t ≥ 0` can carry shortfall. -/
lemma half_point {D : Set PQ} {v1 v2 z1 z2 zm r S1 S2 M : ℝ} (v0 : 0 ≤ v1) (hv : v1 < v2) (v3 : v2 ≤ 1 / 3)
    (hz : ZOK v1 v2 z1 z2) (m1 : z1 ≤ zm) (m2 : z2 ≤ zm) (r0 : 0 ≤ r) (hr : r ^ 2 * nsq (dir v2) ≤ 1) (hsup : 0 ≤ zm ^ 2 - r ^ 2)
    (hS1 : √(nsq (dir v1)) ≤ S1) (hS2 : √(nsq (dir v2)) ≤ S2) {z : PQ} (hD : z ∈ D) (hB : 0 < Bb) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (h1 : nsq z * S1 - 2 * ip (dir v1) z ≤ M - ε * Bb) (h2 : nsq z * S2 - 2 * ip (dir v2) z ≤ M + ε * Bb) :
    volume.real (KD D ∩ Cone v1 v2) ≤ (v2 - v1) / 2 * (zm ^ 2 - r ^ 2) * cl ((M + Bb) / (2 * Bb)) := by
  have hd : 0 < v2 - v1 := by linarith
  have hfin : ∀ s, volume (KD D ∩ s) ≠ ⊤ := fun s => ne_top_of_le_ne_top (volume_KD_ne D) (measure_mono inter_subset_left)
  -- the parameter of a point
  have par : ∀ y ∈ KD D ∩ Cone v1 v2, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ y.2 = (v1 + t * (v2 - v1)) * y.1 ∧ 0 ≤ M + ε * Bb * (2 * t - 1) := by
    rintro y ⟨hy, hc⟩
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := (mem_Cone_iff hv y).1 hc
    refine ⟨b / (a + b), by positivity, by rw [div_le_one hab]; linarith, by rw [L_apply]; field_simp; ring, ?_⟩
    have k1 := hy.2.2.1 z hD
    have k2 := sqrt_nsq_L (v1 := v1) (v2 := v2) ha hb
    have hn := PartA1.nsq_nonneg z
    rw [ip_L] at k1
    have k3 : √(nsq (L v1 v2 (a, b))) * nsq z ≤ (a * S1 + b * S2) * nsq z :=
      mul_le_mul_of_nonneg_right (k2.trans (by gcongr)) hn
    have k4 : 0 ≤ a * (M - ε * Bb) + b * (M + ε * Bb) := by nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
    have e : M + ε * Bb * (2 * (b / (a + b)) - 1) = (a * (M - ε * Bb) + b * (M + ε * Bb)) / (a + b) := by field_simp; ring
    rw [e]; positivity
  set c := (M + Bb) / (2 * Bb) with hc
  have hcM : M = 2 * Bb * c - Bb := by rw [hc]; field_simp; ring
  rcases le_or_gt c 0 with h | h
  · -- no direction, up to one ray
    have hle : ∀ η : ℝ, 0 < η → η < 1 → volume.real (KD D ∩ Cone v1 v2) ≤ η := by
      intro η hη0 hη1
      have hsm : zm ^ 2 - r ^ 2 ≤ zm ^ 2 := by nlinarith [sq_nonneg r]
      set κ := η / (zm ^ 2 + 1) with hκ
      have hκ0 : 0 < κ := by positivity
      have hκ1 : κ < 1 := by rw [hκ, div_lt_one (by positivity)]; nlinarith [sq_nonneg zm]
      have fin : κ * (v2 - v1) / 2 * (zm ^ 2 - r ^ 2) ≤ η := by
        have : κ * (zm ^ 2 + 1) = η := by rw [hκ]; field_simp
        have h5 : v2 - v1 ≤ 1 := by linarith
        have : κ * (zm ^ 2 - r ^ 2) ≤ η := by nlinarith
        have : 0 ≤ κ * (zm ^ 2 - r ^ 2) := by positivity
        nlinarith
      have g1 : 0 < κ * (v2 - v1) := mul_pos hκ0 hd
      have g2 : κ * (v2 - v1) < v2 - v1 := by nlinarith
      rcases hε with rfl | rfl
      · refine le_trans (measureReal_mono (s₂ := KD D ∩ Cone (v2 - κ * (v2 - v1)) v2) ?_ (hfin _)) ((sup_area v0 hv v3 (by linarith) (by linarith) le_rfl hz m1 m2 r0 hr).trans (by linarith))
        rintro y hy
        obtain ⟨t, t0, t1, e, ht⟩ := par y hy
        have ht1 : t = 1 := by nlinarith
        refine ⟨hy.1, hy.2.1, ?_, hy.2.2.2⟩
        rw [e, ht1]; have := hy.2.1; nlinarith [mul_pos hκ0 hd]
      · refine le_trans (measureReal_mono (s₂ := KD D ∩ Cone v1 (v1 + κ * (v2 - v1))) ?_ (hfin _)) ((sup_area v0 hv v3 le_rfl (by linarith) (by linarith) hz m1 m2 r0 hr).trans (by linarith))
        rintro y hy
        obtain ⟨t, t0, t1, e, ht⟩ := par y hy
        have ht1 : t = 0 := by nlinarith
        refine ⟨hy.1, hy.2.1, hy.2.2.1, ?_⟩
        rw [e, ht1]; have := hy.2.1; nlinarith [mul_pos hκ0 hd]
    have h0 : volume.real (KD D ∩ Cone v1 v2) ≤ 0 := by
      by_contra hn
      have hp := not_le.1 hn
      have := hle (min (volume.real (KD D ∩ Cone v1 v2) / 2) (1 / 2)) (by positivity) (by linarith [min_le_right (volume.real (KD D ∩ Cone v1 v2) / 2) (1 / 2)])
      linarith [min_le_left (volume.real (KD D ∩ Cone v1 v2) / 2) (1 / 2)]
    refine h0.trans (mul_nonneg (by positivity) (cl_nonneg _))
  rcases le_or_gt 1 c with h' | h'
  · have : cl c = 1 := le_antisymm (cl_le_one _) (le_min le_rfl (h'.trans (le_max_right _ _)))
    rw [this, mul_one]
    exact sup_area v0 hv v3 le_rfl hv le_rfl hz m1 m2 r0 hr
  rw [cl_of_mem h.le h'.le]
  have g1 : 0 < c * (v2 - v1) := mul_pos h hd
  have g2 : c * (v2 - v1) < v2 - v1 := by nlinarith
  rcases hε with rfl | rfl
  · refine le_trans (measureReal_mono (s₂ := KD D ∩ Cone (v2 - c * (v2 - v1)) v2) ?_ (hfin _)) ((sup_area v0 hv v3 (by linarith) (by linarith) le_rfl hz m1 m2 r0 hr).trans (le_of_eq (by ring)))
    rintro y hy
    obtain ⟨t, t0, t1, e, ht⟩ := par y hy
    have ht1 : 1 - c ≤ t := by nlinarith
    refine ⟨hy.1, hy.2.1, ?_, hy.2.2.2⟩
    rw [e]; refine mul_le_mul_of_nonneg_right ?_ hy.2.1.le; nlinarith
  · refine le_trans (measureReal_mono (s₂ := KD D ∩ Cone v1 (v1 + c * (v2 - v1))) ?_ (hfin _)) ((sup_area v0 hv v3 le_rfl (by linarith) (by linarith) hz m1 m2 r0 hr).trans (le_of_eq (by ring)))
    rintro y hy
    obtain ⟨t, t0, t1, e, ht⟩ := par y hy
    have ht1 : t ≤ c := by nlinarith
    refine ⟨hy.1, hy.2.1, hy.2.2.1, ?_⟩
    rw [e]; refine mul_le_mul_of_nonneg_right ?_ hy.2.1.le; nlinarith

end
end SigmaFourteen.PartD
