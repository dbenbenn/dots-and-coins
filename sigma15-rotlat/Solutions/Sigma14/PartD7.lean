import Solutions.Sigma14.PartD6
/-!
# The leaves integrated over the rotations
-/
set_option autoImplicit false
namespace SigmaFourteen.PartD
open MeasureTheory Set PartC1 PartC2 Check

noncomputable section
set_option maxRecDepth 20000

/-- the integral over the rotations from a pointwise bound in the scaled angle -/
lemma Q_le_avg {r α0 θ v1 v2 : ℝ} (hθ : 0 < θ) {G : ℝ → ℝ} (hG : Continuous G)
    (h : ∀ φ, |φ| ≤ θ → SK v1 v2 (circ r (α0 + φ)) ≤ G (φ / θ)) : Q r (α0 - θ) (α0 + θ) v1 v2 ≤ θ * ∫ τ in (-1 : ℝ)..1, G τ := by
  have e : Q r (α0 - θ) (α0 + θ) v1 v2 = ∫ φ in (-θ)..θ, SK v1 v2 (circ r (α0 + φ)) := by
    rw [intervalIntegral.integral_comp_add_left (fun α => SK v1 v2 (circ r α)) α0]; rfl
  have i1 : IntervalIntegrable (fun φ => SK v1 v2 (circ r (α0 + φ))) volume (-θ) θ :=
    PartA2.intervalIntegrable_of_bdd ((measurable_SK v1 v2).comp ((PartA2.continuous_circ r).comp (by fun_prop)).measurable)
      (fun _ => SK_nonneg _ _ _) (fun _ => SK_le_two _ _ _) _ _
  rw [e]
  calc _ ≤ ∫ φ in (-θ)..θ, G (φ / θ) :=
        intervalIntegral.integral_mono_on (by linarith) i1 ((hG.comp (by fun_prop)).intervalIntegrable _ _) fun φ hφ => h φ (abs_le.2 hφ)
    _ = _ := by rw [intervalIntegral.integral_comp_div G hθ.ne', neg_div, div_self hθ.ne', smul_eq_mul]

lemma Q_le_const {r α0 θ v1 v2 c : ℝ} (hθ : 0 < θ) (h : ∀ φ, |φ| ≤ θ → SK v1 v2 (circ r (α0 + φ)) ≤ c) :
    Q r (α0 - θ) (α0 + θ) v1 v2 ≤ 2 * θ * c := by
  refine (Q_le_avg (G := fun _ => c) hθ continuous_const h).trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- the box of rotations `|φ| ≤ θ` around `α₀`, all at radius `r`, and the integers that describe it -/
structure Bx (P Q hu hw h0 du qd : ℕ) (r α0 θ ρ : ℝ) : Prop where
  pos : 0 < θ
  dec : ∃ δ, 0 ≤ δ ∧ δ ≤ 2 ^ (-(33 : ℤ)) ∧ ∀ φ, |φ| ≤ θ → Dec (xr P Q) (ρ * Real.sin φ / √3) (ρ * Real.cos φ - 1) δ (circ r (α0 + φ))
  u : ∀ φ, |φ| ≤ θ → |ρ * Real.sin φ / √3| ≤ (hu : ℝ) / 2 ^ 40
  w : ∀ φ, |φ| ≤ θ → |ρ * Real.cos φ - 1| ≤ (hw : ℝ) / 2 ^ 40
  du : ∀ φ, |φ| ≤ θ → |ρ * Real.sin φ / √3 - (h0 : ℝ) / 2 ^ 40 * (φ / θ)| ≤ (du : ℝ) / 2 ^ 40
  hq : nsq (xr P Q) * (3 * ((hu : ℝ) / 2 ^ 40) ^ 2 + ((hw : ℝ) / 2 ^ 40) ^ 2) ≤ qd / 2 ^ 89

variable {P Q hu hw h0 du qd V1 V2 s1 s2 r1 r2 z1 z2 N T1 T2 W1 W2 L1 L2 : ℕ} {r α0 θ ρ : ℝ} {cs : List Cp} {c : Cp}

lemma Bx.inBox (h : Bx P Q hu hw h0 du qd r α0 θ ρ) {φ : ℝ} (hφ : |φ| ≤ θ) : InBox P Q hu hw qd (circ r (α0 + φ)) := by
  obtain ⟨δ, a, b, d⟩ := h.dec
  exact ⟨⟨_, _, δ, d φ hφ, a, b, h.u φ hφ, h.w φ hφ⟩, h.hq⟩

/-- the condition of one ray in the half-plane leaf -/
lemma ray_bound {x0 l y x : PQ} {u w δ S q : ℝ} (hd : Dec x0 u w δ x) (h0 : 0 ≤ δ) (h1 : δ ≤ 2 ^ (-(33 : ℤ))) (hz : nsq (x + l) ≤ 4 ^ 2)
    (hy : nsq y ≤ 4 / 3) (hS : 1 ≤ S) (hS2 : S ≤ 2) (hq : nsq x0 * (3 * u ^ 2 + w ^ 2) ≤ q) :
    nsq (x + l) * S - 2 * ip y (x + l) ≤ (nsq (x0 + l) * S - 2 * ip y (x0 + l)) + 2 * u * (ip (x0 + l) (Jv x0) * S - ip y (Jv x0)) +
      2 * w * (ip (x0 + l) x0 * S - ip y x0) + S * q + 2 ^ (-(28 : ℤ)) := by
  have hS0 : 0 < S := by linarith
  have k := (abs_le.1 (key_err (m := 1 / S) hd h0 h1 hz hy (by positivity) (by rw [div_le_div_iff₀ hS0 (by norm_num)]; linarith))).2
  have k2 := mul_le_mul_of_nonneg_left k hS0.le
  have e : S * (nsq (x + l) - 2 * (1 / S) * ip y (x + l) - (nsq (x0 + l) - 2 * (1 / S) * ip y (x0 + l) + 2 * u * (ip (x0 + l) (Jv x0) - 1 / S * ip y (Jv x0)) +
      2 * w * (ip (x0 + l) x0 - 1 / S * ip y x0) + nsq x0 * (3 * u ^ 2 + w ^ 2))) =
      (nsq (x + l) * S - 2 * ip y (x + l)) - ((nsq (x0 + l) * S - 2 * ip y (x0 + l)) + 2 * u * (ip (x0 + l) (Jv x0) * S - ip y (Jv x0)) +
      2 * w * (ip (x0 + l) x0 * S - ip y x0) + S * (nsq x0 * (3 * u ^ 2 + w ^ 2))) := by field_simp
  rw [e] at k2
  have h3 := mul_le_mul_of_nonneg_left hq hS0.le
  have h4 : S * 2 ^ (-(29 : ℤ)) ≤ 2 ^ (-(28 : ℤ)) := by
    have : (2 : ℝ) ^ (-(28 : ℤ)) = 2 * 2 ^ (-(29 : ℤ)) := by norm_num
    rw [this]; gcongr
  linarith

lemma sq_mono_abs {u h : ℝ} (hu : |u| ≤ h) : u ^ 2 ≤ h ^ 2 := sq_le_sq' (abs_le.1 hu).1 (abs_le.1 hu).2

set_option maxHeartbeats 1000000 in
/-- **half-plane leaf** -/
lemma leafH (h : VOK V1 V2 s1 s2 r1 r2 z1 z2) (hb : Bx P Q hu hw h0 du qd r α0 θ ρ)
    (hl : ∀ φ, |φ| ≤ θ → Lst (circ r (α0 + φ)) (vr V1) (vr V2) cs) (hc : c ∈ cs) (hq : CQ P Q V1 V2 c.a c.b N T1 T2 W1 W2 L1 L2) (hL : 1 ≤ L1 * L2) :
    PartD.Q r (α0 - θ) (α0 + θ) (vr V1) (vr V2) ≤ θ * (vr V2 - vr V1) * ((vH P Q hu hw h0 du qd V1 V2 s1 s2 r2 z1 z2 N T1 T2 W1 W2 L1 L2 : ℝ) / 2 ^ 80) := by
  obtain ⟨sup, Sp, Sm, A, Bb, e, hA, hB, hs⟩ := vH_spec (hu := hu) (hw := hw) (h0 := h0) (du := du) (qd := qd) (s1 := s1) (s2 := s2) (r2 := r2) (z1 := z1) (z2 := z2) hq hL
  rw [e]
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  have hB' : (0 : ℝ) < Bb := by exact_mod_cast hB
  have hv := vr_lt h.lt
  have hS1 : 1 ≤ (s1 : ℝ) / 2 ^ 40 := by
    have := h.hs1; have n1 := nsq_dV_ge V1
    exact le_of_sq_le_sq (by linarith) (by positivity)
  have hS12 : (s1 : ℝ) / 2 ^ 40 ≤ s2 / 2 ^ 40 := by have : (s1 : ℝ) ≤ s2 := by exact_mod_cast h.h12
                                                    gcongr
  obtain ⟨k1, k2, p1, p2, -, -, l1, l2, q1, q2⟩ := h.unit
  -- names
  have hsA := hs.A
  have hsB := hs.Bb
  have hsC := hs.C
  have hsS := hs.sup
  set x0 := xr P Q with hx0
  set l := xr c.a c.b with hl0
  set t := ip (x0 + l) (Jv x0) with ht
  set w0 := ip (x0 + l) x0 with hw0
  set a1 := t * (s1 / 2 ^ 40) - ip (dV V1) (Jv x0) with ha1
  set a2 := t * (s2 / 2 ^ 40) - ip (dV V2) (Jv x0) with ha2
  set o1 := w0 * (s1 / 2 ^ 40) - ip (dV V1) x0 with ho1
  set o2 := w0 * (s2 / 2 ^ 40) - ip (dV V2) x0 with ho2
  set c1 := nsq (x0 + l) * (s1 / 2 ^ 40) - 2 * ip (dV V1) (x0 + l) with hc1
  set c2 := nsq (x0 + l) * (s2 / 2 ^ 40) - 2 * ip (dV V2) (x0 + l) with hc2
  obtain ⟨ε, hε, hεc⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ c2 - c1 = ε * |c1 - c2| := by
    rcases le_total c1 c2 with hh | hh
    · exact ⟨1, .inl rfl, by rw [abs_of_nonpos (by linarith)]; ring⟩
    · exact ⟨-1, .inr rfl, by rw [abs_of_nonneg (by linarith)]; ring⟩
  obtain ⟨κ, hκ, hκa⟩ : ∃ κ : ℝ, (κ = 1 ∨ κ = -1) ∧ a1 + a2 = κ * |a1 + a2| := by
    rcases le_total 0 (a1 + a2) with hh | hh
    · exact ⟨1, .inl rfl, by rw [abs_of_nonneg hh]; ring⟩
    · exact ⟨-1, .inr rfl, by rw [abs_of_nonpos hh]; ring⟩
  set C : ℝ := (Sp : ℝ) - Sm with hC
  have hh0 : (0 : ℝ) ≤ h0 := by positivity
  have pt : ∀ φ, |φ| ≤ θ → SK (vr V1) (vr V2) (circ r (α0 + φ)) ≤
      (vr V2 - vr V1) / 2 * (sup / 2 ^ 80) * cl ((C + A * (κ * (φ / θ)) + Bb) / (2 * Bb)) := by
    intro φ hφ
    obtain ⟨δ, d0, d1, dd⟩ := hb.dec
    have hd := dd φ hφ
    have hu' := hb.u φ hφ
    have hw' := hb.w φ hφ
    have hdu := hb.du φ hφ
    have hτ : |φ / θ| ≤ 1 := by rw [abs_div, abs_of_pos hb.pos, div_le_one hb.pos]; exact hφ
    set τ := φ / θ
    set u := ρ * Real.sin φ / √3
    set w := ρ * Real.cos φ - 1
    have hlst := hl φ hφ
    have hq' : nsq x0 * (3 * u ^ 2 + w ^ 2) ≤ qd / 2 ^ 89 := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (PartA1.nsq_nonneg _)) hb.hq
      linarith [sq_mono_abs hu', sq_mono_abs hw']
    have hQ0 : (0 : ℝ) ≤ qd / 2 ^ 89 := by positivity
    have b1 : nsq (circ r (α0 + φ) + l) * (s1 / 2 ^ 40) - 2 * ip (dV V1) (circ r (α0 + φ) + l) ≤ c1 + 2 * u * a1 + 2 * w * o1 + s1 / 2 ^ 40 * (qd / 2 ^ 89) + 2 ^ (-(28 : ℤ)) := ray_bound (l := l) hd d0 d1 (hlst.bd c hc) (nsq_dV_le (h.lt.le.trans h.le)) hS1 (hS12.trans h.hs) hq'
    have b2 : nsq (circ r (α0 + φ) + l) * (s2 / 2 ^ 40) - 2 * ip (dV V2) (circ r (α0 + φ) + l) ≤ c2 + 2 * u * a2 + 2 * w * o2 + s2 / 2 ^ 40 * (qd / 2 ^ 89) + 2 ^ (-(28 : ℤ)) := ray_bound (l := l) hd d0 d1 (hlst.bd c hc) (nsq_dV_le h.le) (hS1.trans hS12) h.hs hq'
    have hS1q : (s1 : ℝ) / 2 ^ 40 * (qd / 2 ^ 89) ≤ s2 / 2 ^ 40 * (qd / 2 ^ 89) := mul_le_mul_of_nonneg_right hS12 hQ0
    -- one ray
    have ray : ∀ a o a' : ℝ, |a| ≤ max |a1| |a2| → |o| ≤ max |o1| |o2| → 2 * a = a1 + a2 + a' → |a'| = |a1 - a2| →
        2 * u * a + 2 * w * o ≤ h0 / 2 ^ 40 * (|a1 + a2| * (κ * τ)) + h0 / 2 ^ 40 * |a1 - a2| + 2 * (du / 2 ^ 40) * max |a1| |a2| + 2 * (hw / 2 ^ 40) * max |o1| |o2| := by
      intro a o a' ha ho haa ha'
      have t1 : w * o ≤ hw / 2 ^ 40 * max |o1| |o2| := by
        refine (le_abs_self _).trans ?_; rw [abs_mul]; exact mul_le_mul hw' ho (abs_nonneg _) (by positivity)
      have t2 : (u - h0 / 2 ^ 40 * τ) * a ≤ du / 2 ^ 40 * max |a1| |a2| := by
        refine (le_abs_self _).trans ?_; rw [abs_mul]; exact mul_le_mul hdu ha (abs_nonneg _) (by positivity)
      have t3 : τ * a' ≤ |a1 - a2| := by
        refine (le_abs_self _).trans ?_; rw [abs_mul, ha']; exact mul_le_of_le_one_left (abs_nonneg _) hτ
      have t4 : h0 / 2 ^ 40 * (τ * a') ≤ h0 / 2 ^ 40 * |a1 - a2| := mul_le_mul_of_nonneg_left t3 (by positivity)
      have t5 : 2 * (h0 / 2 ^ 40 * τ) * a = h0 / 2 ^ 40 * (|a1 + a2| * (κ * τ)) + h0 / 2 ^ 40 * (τ * a') := by
        have : 2 * (h0 / 2 ^ 40 * τ) * a = h0 / 2 ^ 40 * τ * (a1 + a2 + a') := by rw [← haa]; ring
        rw [this, hκa]; simp only [abs_mul, abs_abs]
        have : |κ| = 1 := by rcases hκ with rfl | rfl <;> simp
        rw [this]; ring
      nlinarith
    have m1 := ray a1 o1 (a1 - a2) (le_max_left _ _) (le_max_left _ _) (by ring) rfl
    have m2 := ray a2 o2 (a2 - a1) (le_max_right _ _) (le_max_right _ _) (by ring) (abs_sub_comm _ _)
    have hκτ : -1 ≤ κ * τ := by
      have := abs_le.1 hτ
      rcases hκ with rfl | rfl <;> linarith
    have hε1 : -1 ≤ -ε := by rcases hε with rfl | rfl <;> norm_num
    set R := h0 / 2 ^ 40 * (|a1 + a2| * (κ * τ)) + h0 / 2 ^ 40 * |a1 - a2| + 2 * (du / 2 ^ 40) * max |a1| |a2| + 2 * (hw / 2 ^ 40) * max |o1| |o2| with hR
    -- the integers dominate
    have big : ((c1 + c2) / 2 + R + s2 / 2 ^ 40 * (qd / 2 ^ 89) + 2 ^ (-(28 : ℤ))) * 2 ^ 161 ≤ C + A * (κ * τ) - 1 := by
      have e28 : (2 : ℝ) ^ (-(28 : ℤ)) * 2 ^ 161 = 2 ^ 133 := by norm_num
      have e1 : ((c1 + c2) / 2 + R + s2 / 2 ^ 40 * (qd / 2 ^ 89) + 2 ^ (-(28 : ℤ))) * 2 ^ 161 =
        (c1 + c2) * 2 ^ 160 + 2 * (qd / 2 ^ 89) * (s2 / 2 ^ 40) * 2 ^ 160 + 2 ^ 133 + 4 * hw * max |o1| |o2| * 2 ^ 120 + 2 * h0 * |a1 - a2| * 2 ^ 120 +
          4 * du * max |a1| |a2| * 2 ^ 120 + 2 * h0 * |a1 + a2| * 2 ^ 120 * (κ * τ) := by
        rw [← e28, hR]; ring
      have e2 : (A : ℝ) * (κ * τ) = 2 * h0 * |a1 + a2| * 2 ^ 120 * (κ * τ) + κ * τ := by rw [hsA]; ring
      rw [e1, e2]
      have : (2 : ℝ) ^ 133 ≤ 2 ^ 134 := by norm_num
      linarith
    generalize hG : (c1 + c2) / 2 + R + s2 / 2 ^ 40 * (qd / 2 ^ 89) + 2 ^ (-(28 : ℤ)) = G at big
    have g1 : nsq (circ r (α0 + φ) + l) * (s1 / 2 ^ 40) - 2 * ip (dV V1) (circ r (α0 + φ) + l) ≤ (C + A * (κ * τ)) / 2 ^ 161 - ε * (Bb / 2 ^ 161) := by
      have hh : c1 = (c1 + c2) / 2 - ε * |c1 - c2| / 2 := by linarith
      refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 161)
      have e3 : ((C + A * (κ * τ)) / 2 ^ 161 - ε * (Bb / 2 ^ 161)) * 2 ^ 161 = C + A * (κ * τ) - ε * Bb := by ring
      rw [e3, hsB]
      have : nsq (circ r (α0 + φ) + l) * (s1 / 2 ^ 40) - 2 * ip (dV V1) (circ r (α0 + φ) + l) ≤ G - ε * |c1 - c2| / 2 := by
        rw [← hG]; linarith
      have := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 2 ^ 161)
      have e6 : (G - ε * |c1 - c2| / 2) * 2 ^ 161 = G * 2 ^ 161 - ε * (|c1 - c2| * 2 ^ 160) := by ring
      rw [e6] at this
      linarith
    have g2 : nsq (circ r (α0 + φ) + l) * (s2 / 2 ^ 40) - 2 * ip (dV V2) (circ r (α0 + φ) + l) ≤ (C + A * (κ * τ)) / 2 ^ 161 + ε * (Bb / 2 ^ 161) := by
      have hh : c2 = (c1 + c2) / 2 + ε * |c1 - c2| / 2 := by linarith
      have hε2 : -1 ≤ ε := by rcases hε with rfl | rfl <;> norm_num
      refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 161)
      have e3 : ((C + A * (κ * τ)) / 2 ^ 161 + ε * (Bb / 2 ^ 161)) * 2 ^ 161 = C + A * (κ * τ) + ε * Bb := by ring
      rw [e3, hsB]
      have : nsq (circ r (α0 + φ) + l) * (s2 / 2 ^ 40) - 2 * ip (dV V2) (circ r (α0 + φ) + l) ≤ G + ε * |c1 - c2| / 2 := by
        rw [← hG]; linarith
      have := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 2 ^ 161)
      have e6 : (G + ε * |c1 - c2| / 2) * 2 ^ 161 = G * 2 ^ 161 + ε * (|c1 - c2| * 2 ^ 160) := by ring
      rw [e6] at this
      linarith
    have zm1 : (z1 : ℝ) / 2 ^ 40 ≤ ((max z1 z2 : ℕ) : ℝ) / 2 ^ 40 := by gcongr; exact le_max_left _ _
    have zm2 : (z2 : ℝ) / 2 ^ 40 ≤ ((max z1 z2 : ℕ) : ℝ) / 2 ^ 40 := by gcongr; exact le_max_right _ _
    have hr0 : (0 : ℝ) ≤ (r2 : ℝ) / 2 ^ 40 := by positivity
    have hsup : 0 ≤ (((max z1 z2 : ℕ) : ℝ) / 2 ^ 40) ^ 2 - ((r2 : ℝ) / 2 ^ 40) ^ 2 := by
      have : (r2 : ℝ) / 2 ^ 40 ≤ ((max z1 z2 : ℕ) : ℝ) / 2 ^ 40 := (q2.trans l2).trans zm2
      exact sub_nonneg.2 (pow_le_pow_left₀ hr0 this 2)
    have key := half_point (D := Cs (circ r (α0 + φ)) cs) (Bb := Bb / 2 ^ 161) (vr_nonneg _) hv (vr_le h.le) h.hz zm1 zm2 hr0 h.hr2 hsup
      (Real.sqrt_le_iff.2 ⟨by positivity, h.hs1⟩) (Real.sqrt_le_iff.2 ⟨by positivity, h.hs2⟩) (z := circ r (α0 + φ) + l) ⟨c, hc, rfl⟩ (by positivity) hε g1 g2
    refine hlst.SK_le.trans (key.trans ?_)
    have e5 : ((C + A * (κ * τ)) / 2 ^ 161 + Bb / 2 ^ 161) / (2 * (Bb / 2 ^ 161)) = (C + A * (κ * τ) + Bb) / (2 * Bb) := by field_simp
    rw [e5]
    refine mul_le_mul_of_nonneg_right ?_ (cl_nonneg _)
    exact mul_le_mul_of_nonneg_left hsS (by linarith)
  have hcont : Continuous fun τ : ℝ => (vr V2 - vr V1) / 2 * (sup / 2 ^ 80) * cl ((C + A * (κ * τ) + Bb) / (2 * Bb)) :=
    continuous_const.mul (continuous_cl.comp (by fun_prop))
  refine (Q_le_avg hb.pos hcont pt).trans ?_
  have flip : ∫ τ in (-1 : ℝ)..1, cl ((C + A * (κ * τ) + Bb) / (2 * Bb)) = ∫ τ in (-1 : ℝ)..1, cl ((C + A * τ + Bb) / (2 * Bb)) := by
    rcases hκ with rfl | rfl
    · simp only [one_mul]
    · have := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) fun τ => cl ((C + A * τ + Bb) / (2 * Bb))
      simp only [neg_neg] at this
      simpa only [neg_mul, one_mul] using this
  rw [intervalIntegral.integral_const_mul, flip]
  have fin := vH2_spec (s := sup) hA hB (le_refl C)
  have hv' : 0 ≤ vr V2 - vr V1 := by linarith
  calc _ = θ * (vr V2 - vr V1) / 2 / 2 ^ 80 * (sup * ∫ τ in (-1 : ℝ)..1, cl ((C + A * τ + Bb) / (2 * Bb))) := by ring
    _ ≤ θ * (vr V2 - vr V1) / 2 / 2 ^ 80 * (2 * (vH2 sup Sp Sm A Bb : ℝ)) := by
        refine mul_le_mul_of_nonneg_left fin ?_
        have := hb.pos.le; positivity
    _ = _ := by ring

end
end SigmaFourteen.PartD
