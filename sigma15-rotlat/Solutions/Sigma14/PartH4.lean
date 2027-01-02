import Solutions.Sigma14.PartH3
/-!
# One piece: from the integer tests to `piece_real`
-/
set_option autoImplicit false
namespace SigmaFourteen.PartH
open MeasureTheory Set

noncomputable def dA : ℝ := Real.pi / 6 / 2 ^ 16

lemma dA_pos : 0 < dA := by unfold dA; have := Real.pi_pos; positivity
lemma dA_lt : dA < 1 / 2 ^ 15 := by
  unfold dA; have := Real.pi_lt_d2; rw [div_div, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
lemma th_eq (j : ℕ) : th j = j * dA := rfl

lemma sqrt3_lt : √3 < 2 := by
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
lemma sqrt3_pos : 0 < √3 := Real.sqrt_pos.2 (by norm_num)

@[simp] lemma shl_raw (a b : ℕ) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
@[simp] lemma shr_raw (a b : ℕ) : Nat.shiftRight a b = a / 2 ^ b := Nat.shiftRight_eq_div_pow a b
@[simp] lemma land_raw1 (a : ℕ) : Nat.land a 1 = a % 2 := by simpa using Nat.and_two_pow_sub_one_eq_mod a 1

/-- the cast identity of the constant parts -/
lemma n0_cast (W tb1 tb2 D1 D2 : ℕ) :
    ((n0p W tb1 tb2 D1 D2 : ℕ) : ℝ) - ((n0n tb1 tb2 D1 D2 : ℕ) : ℝ) =
      W + 256 * (((tb1 : ℝ) - 2 ^ 19) * ((D1 : ℝ) - DB) + ((tb2 : ℝ) - 2 ^ 19) * ((D2 : ℝ) - DB)) := by
  have e1 : (DB : ℝ) = ((DB : ℕ) : ℝ) := rfl
  unfold n0p n0n
  simp only [shl_raw, Nat.add_eq, Nat.mul_eq]
  push_cast
  generalize ((DB : ℕ) : ℝ) = d
  ring

lemma ep_cast (tb1 tb2 Y1a Y2a Y1b Y2b : ℕ) :
    ((epl tb1 tb2 Y1a Y2a Y1b Y2b : ℕ) : ℝ) - ((emi tb1 tb2 Y1a Y2a Y1b Y2b : ℕ) : ℝ) =
      3 * ((tb1 : ℝ) - 2 ^ 19) * ((Y2b : ℝ) - Y2a) - ((tb2 : ℝ) - 2 ^ 19) * ((Y1b : ℝ) - Y1a) := by
  unfold epl emi
  simp only [shl_raw, Nat.add_eq, Nat.mul_eq]
  push_cast
  ring


lemma abs_sig {σ : ℝ} (hσ : σ ^ 2 = 1) : |σ| = 1 :=
  (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).1 (by rw [sq_abs]; exact hσ)

lemma sqrt3_gt : (4:ℝ) / 3 < √3 := by
  have h := Real.sqrt_nonneg 3
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

lemma err_slope {σ κ β1 β2 d1 d2 : ℝ} (hσ : σ ^ 2 = 1) (hκ0 : 0 < κ) (hκ : κ ≤ 2) (hb1 : |β1| ≤ 2 / 3) (hb2 : |β2| ≤ 2 / 3)
    (hd1 : |d1| ≤ 1 / 2 ^ 44) (hd2 : |d2| ≤ 1 / 2 ^ 44) :
    σ / √3 * κ * (3 * β1 * d2 - β2 * d1) ≤ 1 / 2 ^ 42 := by
  refine (le_abs_self _).trans ?_
  have h3 := sqrt3_gt
  have h3' : 0 < √3 := by linarith
  rw [abs_mul, abs_mul, abs_div, abs_sig hσ, abs_of_pos h3', abs_of_pos hκ0]
  have e1 : |3 * β1 * d2 - β2 * d1| ≤ 3 * (2 / 3) * (1 / 2 ^ 44) + (2 / 3) * (1 / 2 ^ 44) := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)]
      gcongr
    · rw [abs_mul]; gcongr
  have e2 : 1 / √3 * κ ≤ 3 / 4 * 2 := by
    rw [one_div]
    have : (√3)⁻¹ ≤ 3 / 4 := by
      rw [inv_eq_one_div, div_le_div_iff₀ h3' (by norm_num)]; linarith
    exact mul_le_mul this hκ hκ0.le (by norm_num)
  calc 1 / √3 * κ * |3 * β1 * d2 - β2 * d1| ≤ 3 / 4 * 2 * (3 * (2 / 3) * (1 / 2 ^ 44) + (2 / 3) * (1 / 2 ^ 44)) := by
        gcongr
    _ ≤ 1 / 2 ^ 42 := by norm_num


lemma tst_cast {L Y H : ℕ} (hL : L ≤ Y) (hH : Y ≤ H) :
    ((L : ℝ) - 192 * 2 ^ 46) / 2 ^ 46 ≤ (Y : ℝ) / 2 ^ 46 - 192 ∧ (Y : ℝ) / 2 ^ 46 - 192 ≤ ((H : ℝ) - 192 * 2 ^ 46) / 2 ^ 46 := by
  have h1 : (L : ℝ) ≤ Y := by exact_mod_cast hL
  have h2 : (Y : ℝ) ≤ H := by exact_mod_cast hH
  constructor
  · have : (L : ℝ) / 2 ^ 46 ≤ Y / 2 ^ 46 := by gcongr
    linarith [show ((L : ℝ) - 192 * 2 ^ 46) / 2 ^ 46 = L / 2 ^ 46 - 192 by ring]
  · have : (Y : ℝ) / 2 ^ 46 ≤ H / 2 ^ 46 := by gcongr
    linarith [show ((H : ℝ) - 192 * 2 ^ 46) / 2 ^ 46 = H / 2 ^ 46 - 192 by ring]

lemma rb_abs (x : ℕ) (hx : x < 2 ^ 20) : |((x : ℝ) - 2 ^ 19) * 256 / (3072 * 2 ^ 16)| ≤ 2 / 3 := by
  have h : (x : ℝ) < 2 ^ 20 := by exact_mod_cast hx
  have h0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  rw [abs_le]; constructor
  · rw [le_div_iff₀ (by positivity)]; linarith
  · rw [div_le_iff₀ (by positivity)]; linarith

set_option maxHeartbeats 2000000 in
theorem piece_nat {f : PQ → ℝ} {c s σ : ℝ} (hcs : c ^ 2 + 3 * s ^ 2 = 1) (hσ : σ ^ 2 = 1) (o : PQ)
    (hsym : ∀ x, f (Lm c s σ x + o) = f x) {r r0 ρ : ℝ} {rc O1 O2 a dl Y1a Y2a Y1b Y2b : ℕ}
    (hint : IntervalIntegrable (fun α => f (circ r α)) volume (a * dA) ((a + dl) * dA))
    (hrec : RecOK f ρ rc)
    (hO1 : (O1 : ℝ) = (o.1 + 192) * 2 ^ 46) (hO2 : (O2 : ℝ) = (o.2 + 192) * 2 ^ 46)
    (hr0 : 0 < r0) (hr : 0 < r) (hκ : r ≤ 2 * r0)
    (hρ : |r - r0| + r0 * (dl * dA) ^ 2 / 8 + 1 / 2 ^ 44 ≤ ρ)
    (hdl1 : 1 ≤ dl) (hdl : dl ≤ 256)
    (hYa1 : |(Y1a : ℝ) / 2 ^ 46 - ((Lm c s σ (circ r0 (a * dA)) + o).1 + 192)| ≤ 1 / 2 ^ 45)
    (hYa2 : |(Y2a : ℝ) / 2 ^ 46 - ((Lm c s σ (circ r0 (a * dA)) + o).2 + 192)| ≤ 1 / 2 ^ 45)
    (hYb1 : |(Y1b : ℝ) / 2 ^ 46 - ((Lm c s σ (circ r0 ((a + dl) * dA)) + o).1 + 192)| ≤ 1 / 2 ^ 45)
    (hYb2 : |(Y2b : ℝ) / 2 ^ 46 - ((Lm c s σ (circ r0 ((a + dl) * dA)) + o).2 + 192)| ≤ 1 / 2 ^ 45)
    (t1a : rl1 rc ≤ Y1a) (t1a' : Y1a ≤ rh1 rc) (t2a : rl2 rc ≤ Y2a) (t2a' : Y2a ≤ rh2 rc)
    (t1b : rl1 rc ≤ Y1b) (t1b' : Y1b ≤ rh1 rc) (t2b : rl2 rc ≤ Y2b) (t2b' : Y2b ≤ rh2 rc)
    (hD1 : rl1 rc ≤ O1 + DB) (hD2 : rl2 rc ≤ O2 + DB) :
    ∫ α in (a * dA)..((a + dl) * dA), f (circ r α) ≤
      dl * dA * (((n0p (rW rc) (rb1 rc) (rb2 rc) (O1 + DB - rl1 rc) (O2 + DB - rl2 rc) : ℕ) : ℝ) -
        ((n0n (rb1 rc) (rb2 rc) (O1 + DB - rl1 rc) (O2 + DB - rl2 rc) : ℕ) : ℝ)) / (2 ^ 46 * (3072 * 2 ^ 16)) +
      σ / √3 * (256 / (3072 * 2 ^ 16)) * (r / r0) *
        (((epl (rb1 rc) (rb2 rc) Y1a Y2a Y1b Y2b : ℕ) : ℝ) - ((emi (rb1 rc) (rb2 rc) Y1a Y2a Y1b Y2b : ℕ) : ℝ)) / 2 ^ 46 + 1 / 2 ^ 42 := by
  have hdlR1 : (1 : ℝ) ≤ dl := by exact_mod_cast hdl1
  have hdlR : (dl : ℝ) ≤ 256 := by exact_mod_cast hdl
  have hΔ0 : 0 < (dl : ℝ) * dA := by have := dA_pos; positivity
  have hΔ2 : (dl : ℝ) * dA ≤ 2 := by have := dA_lt; have := dA_pos; nlinarith
  have hend : ((a : ℝ) + dl) * dA = a * dA + dl * dA := by ring
  have h3 := sqrt3_gt
  have h3' : 0 < √3 := by linarith
  set Δ : ℝ := (dl : ℝ) * dA with hΔ
  set lo1 : ℝ := ((rl1 rc : ℝ) - 192 * 2 ^ 46) / 2 ^ 46 with hlo1
  set hi1 : ℝ := ((rh1 rc : ℝ) - 192 * 2 ^ 46) / 2 ^ 46 with hhi1
  set lo2 : ℝ := ((rl2 rc : ℝ) - 192 * 2 ^ 46) / 2 ^ 46 with hlo2
  set hi2 : ℝ := ((rh2 rc : ℝ) - 192 * 2 ^ 46) / 2 ^ 46 with hhi2
  set β1 : ℝ := ((rb1 rc : ℝ) - 2 ^ 19) * 256 / (3072 * 2 ^ 16) with hβ1
  set β2 : ℝ := ((rb2 rc : ℝ) - 2 ^ 19) * 256 / (3072 * 2 ^ 16) with hβ2
  set α0 : ℝ := ((rW rc : ℝ) + 256 * (((rb1 rc : ℝ) - 2 ^ 19) * (192 * 2 ^ 46 - rl1 rc) +
      ((rb2 rc : ℝ) - 2 ^ 19) * (192 * 2 ^ 46 - rl2 rc))) / (2 ^ 46 * (3072 * 2 ^ 16)) with hα0
  have hb1 : |β1| ≤ 2 / 3 := rb_abs _ (by unfold rb1; exact Nat.mod_lt _ (by positivity))
  have hb2 : |β2| ≤ 2 / 3 := rb_abs _ (by unfold rb2; exact Nat.mod_lt _ (by positivity))
  have hρ' : |r - r0| + r0 * Δ ^ 2 / 8 ≤ ρ - 1 / 2 ^ 44 := by linarith
  have hpa := hYa1; have hpa2 := hYa2; have hpb := hYb1; have hpb2 := hYb2
  rw [hend] at hpb hpb2
  obtain ⟨a1l, a1h⟩ := tst_cast t1a t1a'
  obtain ⟨a2l, a2h⟩ := tst_cast t2a t2a'
  obtain ⟨b1l, b1h⟩ := tst_cast t1b t1b'
  obtain ⟨b2l, b2h⟩ := tst_cast t2b t2b'
  have key := piece_real (f := f) hcs hσ o hsym (r := r) (r0 := r0) (a := a * dA) (Δ := Δ)
    (by rw [← hend]; exact hint) α0 β1 β2 ((hi1 - lo1) / 2 + ρ) ((hi2 - lo2) / 2 + ρ / √3) ((lo1 + hi1) / 2) ((lo2 + hi2) / 2) (ρ - 1 / 2 ^ 44)
    (by
      intro x hx1 hx2
      rw [abs_le] at hx1 hx2
      have := hrec x (by linarith [hx1.1]) (by linarith [hx1.2]) (by linarith [hx2.1]) (by linarith [hx2.2])
      refine this.trans (le_of_eq ?_)
      rw [hα0, hβ1, hβ2]
      ring)
    hΔ0 hΔ2 hr0 hρ' ?_ ?_ ?_ ?_
  rotate_left
  · rw [abs_le] at hpa ⊢; constructor <;> linarith [hpa.1, hpa.2]
  · have hq : 1 / 2 ^ 45 ≤ 1 / 2 ^ 44 / √3 := by
      rw [le_div_iff₀ h3']; linarith [sqrt3_lt]
    have e : ρ / √3 - (ρ - 1 / 2 ^ 44) / √3 = 1 / 2 ^ 44 / √3 := by ring
    rw [abs_le] at hpa2 ⊢; constructor <;> linarith [hpa2.1, hpa2.2]
  · rw [abs_le] at hpb ⊢; constructor <;> linarith [hpb.1, hpb.2]
  · have hq : 1 / 2 ^ 45 ≤ 1 / 2 ^ 44 / √3 := by
      rw [le_div_iff₀ h3']; linarith [sqrt3_lt]
    have e : ρ / √3 - (ρ - 1 / 2 ^ 44) / √3 = 1 / 2 ^ 44 / √3 := by ring
    rw [abs_le] at hpb2 ⊢; constructor <;> linarith [hpb2.1, hpb2.2]
  · have hκ0 : 0 < r / r0 := div_pos hr hr0
    have hκ2 : r / r0 ≤ 2 := by rw [div_le_iff₀ hr0]; linarith
    have hc : ∀ x, circ r x = (r / r0) • circ r0 x := by
      intro x
      rw [circ_smul r x, circ_smul r0 x, smul_smul]
      congr 1; field_simp
    have hL : ∀ x, Lm c s σ (circ r x) = (r / r0) • Lm c s σ (circ r0 x) := by
      intro x; rw [hc x, Lm_smul]
    have hL1 : ∀ x, (Lm c s σ (circ r x)).1 = r / r0 * (Lm c s σ (circ r0 x)).1 := by
      intro x; rw [hL x, Prod.smul_fst, smul_eq_mul]
    have hL2 : ∀ x, (Lm c s σ (circ r x)).2 = r / r0 * (Lm c s σ (circ r0 x)).2 := by
      intro x; rw [hL x, Prod.smul_snd, smul_eq_mul]
    rw [hend]
    refine key.trans ?_
    rw [hL1, hL1, hL2, hL2]
    have hd1 : |((Lm c s σ (circ r0 (a * dA + Δ))).1 - (Lm c s σ (circ r0 (a * dA))).1) -
        (((Y1b : ℝ) - Y1a) / 2 ^ 46)| ≤ 1 / 2 ^ 44 := by
      rw [abs_le] at hYa1 hpb ⊢
      simp only [Prod.fst_add] at hYa1 hpb
      constructor <;> linarith [hYa1.1, hYa1.2, hpb.1, hpb.2]
    have hd2 : |((Lm c s σ (circ r0 (a * dA + Δ))).2 - (Lm c s σ (circ r0 (a * dA))).2) -
        (((Y2b : ℝ) - Y2a) / 2 ^ 46)| ≤ 1 / 2 ^ 44 := by
      rw [abs_le] at hYa2 hpb2 ⊢
      simp only [Prod.snd_add] at hYa2 hpb2
      constructor <;> linarith [hYa2.1, hYa2.2, hpb2.1, hpb2.2]
    have herr := err_slope (σ := σ) (κ := r / r0) (β1 := β1) (β2 := β2) hσ hκ0 hκ2 hb1 hb2 hd1 hd2
    have hD1' : ((O1 + DB - rl1 rc : ℕ) : ℝ) = (O1 : ℝ) + (DB : ℝ) - rl1 rc := by
      rw [Nat.cast_sub hD1]; push_cast; ring
    have hD2' : ((O2 + DB - rl2 rc : ℕ) : ℝ) = (O2 : ℝ) + (DB : ℝ) - rl2 rc := by
      rw [Nat.cast_sub hD2]; push_cast; ring
    have hN := n0_cast (rW rc) (rb1 rc) (rb2 rc) (O1 + DB - rl1 rc) (O2 + DB - rl2 rc)
    rw [hD1', hD2', hO1, hO2] at hN
    have hE := ep_cast (rb1 rc) (rb2 rc) Y1a Y2a Y1b Y2b
    rw [hN, hE]
    have e1 : (α0 + β1 * o.1 + β2 * o.2) * Δ = Δ * ((rW rc : ℝ) + 256 * (((rb1 rc : ℝ) - 2 ^ 19) * ((o.1 + 192) * 2 ^ 46 + DB - rl1 rc - DB) +
        ((rb2 rc : ℝ) - 2 ^ 19) * ((o.2 + 192) * 2 ^ 46 + DB - rl2 rc - DB))) / (2 ^ 46 * (3072 * 2 ^ 16)) := by
      rw [hα0, hβ1, hβ2]; field_simp; ring
    have e2 : σ / √3 * (3 * β1 * (r / r0 * (Lm c s σ (circ r0 (a * dA + Δ))).2 - r / r0 * (Lm c s σ (circ r0 (a * dA))).2) -
        β2 * (r / r0 * (Lm c s σ (circ r0 (a * dA + Δ))).1 - r / r0 * (Lm c s σ (circ r0 (a * dA))).1)) =
        σ / √3 * (256 / (3072 * 2 ^ 16)) * (r / r0) * (3 * ((rb1 rc : ℝ) - 2 ^ 19) * ((Y2b : ℝ) - Y2a) - ((rb2 rc : ℝ) - 2 ^ 19) * ((Y1b : ℝ) - Y1a)) / 2 ^ 46
        + σ / √3 * (r / r0) * (3 * β1 * (((Lm c s σ (circ r0 (a * dA + Δ))).2 - (Lm c s σ (circ r0 (a * dA))).2) - (((Y2b : ℝ) - Y2a) / 2 ^ 46))
          - β2 * (((Lm c s σ (circ r0 (a * dA + Δ))).1 - (Lm c s σ (circ r0 (a * dA))).1) - (((Y1b : ℝ) - Y1a) / 2 ^ 46))) := by
      rw [hβ1, hβ2]; ring
    rw [e1, e2]
    linarith [herr]

lemma coef_cast {R5 lp ln : ℕ} (h : R5 * ln ≤ R5 * lp + K60) :
    ((coef R5 lp ln : ℕ) : ℝ) = R5 * ((lp : ℝ) - ln) + 2 ^ 60 := by
  unfold coef
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  rw [Nat.cast_sub h]; push_cast
  have : ((K60 : ℕ) : ℝ) = 2 ^ 60 := by norm_num [K60]
  rw [this]; ring

set_option maxHeartbeats 1000000 in
lemma yk_spec {R0 lp11 ln11 lp12 ln12 O cf sf : ℕ} {L11 L12 θ : ℝ} (hR : R0 ≤ 60 * 2 ^ 40)
    (h1 : lp11 < 16) (h2 : ln11 < 16) (h3 : lp12 < 16) (h4 : ln12 < 16) (hO : 64 * 2 ^ 46 ≤ O)
    (hl11 : (lp11 : ℝ) - ln11 = 2 * L11) (hl12 : (lp12 : ℝ) - ln12 = 2 * L12) (hL : |L11| + |L12| ≤ 2)
    (hcf : |(cf : ℝ) / 2 ^ 60 - Real.cos θ| ≤ 1 / 2 ^ 55) (hsf : |(sf : ℝ) / 2 ^ 60 - Real.sin θ / √3| ≤ 1 / 2 ^ 55)
    (hy : |(R0 : ℝ) / 2 ^ 40 * (L11 * Real.cos θ + L12 * (Real.sin θ / √3))| ≤ 60) :
    |((yk (coef (Nat.shiftLeft R0 5) lp11 ln11) (coef (Nat.shiftLeft R0 5) lp12 ln12) O cf sf : ℕ) : ℝ) / 2 ^ 46 -
      ((O : ℝ) / 2 ^ 46 + (R0 : ℝ) / 2 ^ 40 * (L11 * Real.cos θ + L12 * (Real.sin θ / √3)))| ≤ 1 / 2 ^ 45 := by
  have hR' : (R0 : ℝ) ≤ 60 * 2 ^ 40 := by exact_mod_cast hR
  have hR0 : (0 : ℝ) ≤ R0 := Nat.cast_nonneg R0
  have hK : Nat.shiftLeft R0 5 = R0 * 32 := by rw [shl_raw]; norm_num
  rw [hK]
  have c1 : R0 * 32 * ln11 ≤ R0 * 32 * lp11 + K60 := by
    have : R0 * 32 * ln11 ≤ 60 * 2 ^ 40 * 32 * 16 := by gcongr <;> omega
    have hk : 60 * 2 ^ 40 * 32 * 16 ≤ K60 := by norm_num [K60]
    exact this.trans (hk.trans (Nat.le_add_left _ _))
  have c2 : R0 * 32 * ln12 ≤ R0 * 32 * lp12 + K60 := by
    have : R0 * 32 * ln12 ≤ 60 * 2 ^ 40 * 32 * 16 := by gcongr <;> omega
    have hk : 60 * 2 ^ 40 * 32 * 16 ≤ K60 := by norm_num [K60]
    exact this.trans (hk.trans (Nat.le_add_left _ _))
  have eA := coef_cast c1
  have eB := coef_cast c2
  unfold yk
  simp only [shr_raw, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  set A := coef (R0 * 32) lp11 ln11
  set B := coef (R0 * 32) lp12 ln12
  set X : ℕ := cf * A + sf * B with hX
  have hXr : (X : ℝ) = cf * A + sf * B := by rw [hX]; push_cast; ring
  have hq1 : ((X / 2 ^ 60 : ℕ) : ℝ) ≤ (X : ℝ) / 2 ^ 60 := by
    have := Nat.cast_div_le (α := ℝ) (m := X) (n := 2 ^ 60); rwa [Nat.cast_pow, Nat.cast_ofNat] at this
  have hq2 : (X : ℝ) / 2 ^ 60 < ((X / 2 ^ 60 : ℕ) : ℝ) + 1 := by
    have := Nat.lt_div_mul_add (a := X) (b := 2 ^ 60) (by positivity)
    have h' : (X : ℝ) < ((X / 2 ^ 60 : ℕ) : ℝ) * 2 ^ 60 + 2 ^ 60 := by exact_mod_cast this
    rw [div_lt_iff₀ (by positivity)]; linarith
  -- the exact value
  have hx : (X : ℝ) / 2 ^ 60 = (cf : ℝ) + sf + 2 ^ 46 * ((R0 : ℝ) / 2 ^ 40 * (L11 * ((cf : ℝ) / 2 ^ 60) + L12 * ((sf : ℝ) / 2 ^ 60))) := by
    rw [hXr, eA, eB]; push_cast
    have e1 : (lp11 : ℝ) - ln11 = 2 * L11 := hl11
    have e2 : (lp12 : ℝ) - ln12 = 2 * L12 := hl12
    rw [e1, e2]; field_simp; ring
  -- error of the exact value
  have hcf' := abs_le.1 hcf
  have hsf' := abs_le.1 hsf
  set y' : ℝ := (R0 : ℝ) / 2 ^ 40 * (L11 * ((cf : ℝ) / 2 ^ 60) + L12 * ((sf : ℝ) / 2 ^ 60)) with hy'
  set y : ℝ := (R0 : ℝ) / 2 ^ 40 * (L11 * Real.cos θ + L12 * (Real.sin θ / √3)) with hy0
  have hyy : |2 ^ 46 * (y' - y)| ≤ 1 / 4 := by
    have e : y' - y = (R0 : ℝ) / 2 ^ 40 * (L11 * ((cf : ℝ) / 2 ^ 60 - Real.cos θ) + L12 * ((sf : ℝ) / 2 ^ 60 - Real.sin θ / √3)) := by
      rw [hy', hy0]; ring
    rw [e, abs_mul, abs_of_nonneg (by positivity), abs_mul, abs_of_nonneg (by positivity)]
    have : |L11 * ((cf : ℝ) / 2 ^ 60 - Real.cos θ) + L12 * ((sf : ℝ) / 2 ^ 60 - Real.sin θ / √3)| ≤ 2 * (1 / 2 ^ 55) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      nlinarith [abs_nonneg L11, abs_nonneg L12, abs_nonneg ((cf : ℝ) / 2 ^ 60 - Real.cos θ), abs_nonneg ((sf : ℝ) / 2 ^ 60 - Real.sin θ / √3)]
    calc (2 : ℝ) ^ 46 * ((R0 : ℝ) / 2 ^ 40 * |_|) ≤ 2 ^ 46 * (60 * (2 * (1 / 2 ^ 55))) := by
          gcongr
          rw [div_le_iff₀ (by positivity)]; linarith
      _ ≤ _ := by norm_num
  have hyb := abs_le.1 hy
  have hyyb := abs_le.1 hyy
  set Z : ℝ := 2 ^ 46 * y with hZ
  set t : ℝ := 2 ^ 46 * (y' - y) with ht
  have hZb : -(60 * 2 ^ 46) ≤ Z ∧ Z ≤ 60 * 2 ^ 46 := by
    constructor <;> nlinarith [hyb.1, hyb.2, (by positivity : (0:ℝ) < 2 ^ 46)]
  have hx2 : (X : ℝ) / 2 ^ 60 = (cf : ℝ) + sf + Z + t := by rw [hx, hZ, ht]; ring
  have hO' : (64 : ℝ) * 2 ^ 46 ≤ O := by exact_mod_cast hO
  have hle : cf + sf ≤ X / 2 ^ 60 + O := by
    have : (cf : ℝ) + sf ≤ ((X / 2 ^ 60 : ℕ) : ℝ) + O := by
      have : (2 : ℝ) ^ 46 * 61 ≤ 2 ^ 46 * 64 := by norm_num
      linarith [hx2, hq2, hZb.1, hyyb.1]
    exact_mod_cast this
  rw [Nat.cast_sub hle]; simp only [Nat.cast_add]
  have e : (((X / 2 ^ 60 : ℕ) : ℝ) + O - ((cf : ℝ) + sf)) / 2 ^ 46 - ((O : ℝ) / 2 ^ 46 + y) =
      ((((X / 2 ^ 60 : ℕ) : ℝ) - cf - sf - Z)) / 2 ^ 46 := by rw [hZ]; field_simp; ring
  rw [e, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 ^ 46), div_le_iff₀ (by positivity)]
  rw [abs_le]; constructor <;> linarith [hx2, hq1, hq2, hyyb.1, hyyb.2]

end SigmaFourteen.PartH
