import Solutions.Sigma15.SxTan3
/-!
# Up to 16384 tiles: A tangent arc: `tan` at one point
Copy of `NumTan4.lean` for the unit and the accumulators of `SxDef.lean`, made by `native/pairs/clone`.
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.NF
open SigmaFifteen.Num hiding sq
open SigmaFourteen Arcs Pol

theorem step_eq {a n m : ℝ} (h1 : n ≠ 0) (h2 : m ≠ 0) : 2 * Real.pi * a / n = 2 * Real.pi * (a * m) / (n * m) := by field_simp
theorem turn_eq {T : ℝ} (hT : 0 < T) (α A ω m : ℝ) : (α - (A + ω * (T / (2 * Real.pi))) - m * T) ^ 2 = (2 * Real.pi * α / T - 2 * Real.pi * A / T - ω - m * (2 * Real.pi)) ^ 2 * (T / (2 * Real.pi)) ^ 2 := by
  have := Real.pi_pos.ne'; have := hT.ne'
  rw [← mul_pow]; congr 1; field_simp; ring
theorem tau_lt {h T : ℝ} (h1 : h < 1 / 2) (hT : 0 < T) : h * (T / (2 * Real.pi)) ^ 2 < (T / 4) ^ 2 := by
  have p0 := Real.pi_pos; have p3 := Real.pi_gt_three
  have s0 : 0 < (T / (2 * Real.pi)) ^ 2 := by positivity
  have s1 : (T / 4) ^ 2 = (T / (2 * Real.pi)) ^ 2 * (Real.pi ^ 2 / 4) := by field_simp; ring
  rw [s1, mul_comm]
  exact mul_lt_mul_of_pos_left (by nlinarith) s0
theorem turn_rad {T : ℝ} (hT : 0 < T) (A ω : ℝ) : 2 * Real.pi * (A + ω * (T / (2 * Real.pi))) / T = 2 * Real.pi * A / T + ω := by
  have := Real.pi_pos.ne'; have := hT.ne'; field_simp
/-- the direction of the center from its coordinates in the turned frame -/
theorem center_eq {η l : PQ} {L1 L2 α ω R : ℝ} (hl : l = (L1, L2)) (h1 : Real.cos α * (L1 - η.1) + Real.sin α * (√3 * L2 - √3 * η.2) = -(R * Real.cos ω))
    (h2 : Real.cos α * (√3 * L2 - √3 * η.2) - Real.sin α * (L1 - η.1) = -(R * Real.sin ω)) : η - l = circ R (α + ω) := by
  have hs : √3 ≠ 0 := by positivity
  have k := Real.cos_sq_add_sin_sq α
  subst hl
  refine Prod.ext ?_ ?_
  · simp only [circ, Prod.fst_sub, Real.cos_add]
    linear_combination (-Real.cos α) * h1 + Real.sin α * h2 - (η.1 - L1) * k
  · simp only [circ, Prod.snd_sub, Real.sin_add]
    rw [eq_div_iff hs]
    linear_combination (-Real.sin α) * h1 - Real.cos α * h2 - √3 * (η.2 - L2) * k
/-- the center: summing the rounding errors -/
theorem fin_real {ω' A Q1 Q2 Q3 Q4 f1 f2 f3 f4 E sg : ℝ} (hZ : |sg * ω' - sg * (sg * Q1)| ≤ Q2 + Q1 - Q3 + Q4 + 97) (x2 : Q1 ≤ f1 + 1) (x3 : Q2 ≤ f2 + 1) (x4 : f3 ≤ Q3) (x8 : Q4 ≤ f4 + 1)
    (hE : sg = 1 ∧ E = A + f1 ∨ sg = -1 ∧ E = A - f1) : |A + ω' - E| ≤ f2 + f1 - f3 + f4 + 160 := by
  have Z := abs_le.1 hZ
  rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [abs_le] <;> constructor <;> linarith

section
variable {b : Box} {C : Cell} {idx : ℕ} {η : PQ} {x y : ℝ} {Px Py Pq : Pol} {rc rho : ℕ} {i j : ℤ}
set_option maxHeartbeats 800000 in
/-- **The model of a tangent arc at one point** -/
theorem Ctx.tan_pt (H : Ctx b C idx η x y Px Py Pq rc rho i j) {c s : ℤ} {a q qU qV : ℕ} (hc : |c| ≤ 2 ^ 28) (hs : |s| ≤ 2 ^ 28)
    (hc' : |(c : ℝ) / 2 ^ 28 - Real.cos (tang a)| ≤ 1 / 2 ^ 28) (hs' : |(s : ℝ) / 2 ^ 28 - Real.sin (tang a)| ≤ 1 / 2 ^ 28) {P : Pol}
    (hP : P = pG rc rho (pT ((2 * i + j) * 2 ^ 28) (j * S3) (ptN idx) rc rho Px Py) (cst 0) (pU ((2 * i + j) * 2 ^ 28) (j * S3) c s Px Py) (pV ((2 * i + j) * 2 ^ 28) (j * S3) c s Px Py))
    (hq : Rq q P) (hU : Rq qU (pU ((2 * i + j) * 2 ^ 28) (j * S3) c s Px Py)) (hV : Rq qV (pV ((2 * i + j) * 2 ^ 28) (j * S3) c s Px Py))
    {t : Tan} (ht : t = tanA b C a (bias q) (bias qU) (bias qV)) (hok : t.ok = true) {u : ℝ} (hu : |u| ≤ 1) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hE : |-P.ev x y (2 * p - 1) - (-(P.b + P.xx / 3 + P.yy / 3 + P.zz / 2) + -(P.z * (2 * p - 1)) + max |(P.x : ℝ)| |(P.y : ℝ)| * u)| ≤ (P.n1 : ℝ) - |(P.b : ℝ)| - max |(P.x : ℝ)| |(P.y : ℝ)| - |(P.z : ℝ)|) :
    ∃ c τ : ℝ, |c - t.fc| ≤ t.df ∧ (∃ R : ℝ, 0 ≤ R ∧ η - ptL idx = circ R (rad c)) ∧ |τ - ((1 - p) * t.m0 + p * t.m1 - t.o + t.P * u)| ≤ t.e ∧
      τ < (TU / 4 : ℝ) ^ 2 ∧ ∀ α : ℝ, GG (C.rr p) (rad α) (ptL idx) η ≤ 0 ↔ ∃ m : ℤ, (α - c - m * TU) ^ 2 ≤ τ := by
  have hx := H.hx; have hy := H.hy; have hz := two_sub_one hp
  obtain ⟨nG, v1, v2⟩ := H.value hc hs hc' hs' hP hq hp
  obtain ⟨u1, u2⟩ := H.approx_UV hc hs hc' hs' (2 * p - 1)
  have nU : (pU ((2 * i + j) * 2 ^ 28) (j * S3) c s Px Py).n1 < 2 ^ 157 := (pU_n1 (by norm_num) hc hs H.size.1).trans_lt (by norm_num)
  obtain ⟨g1, g2⟩ := rng_ev hU nU hx hy hz
  obtain ⟨g3, g4⟩ := rng_ev hV (H.n1_V hc hs) hx hy hz
  have rU := ctr28 g1 g2 u1
  have rV := ctr28 g3 g4 u2
  clear g1 g2 g3 g4 u1 u2 nU
  obtain ⟨U, hUU⟩ : ∃ U, U = Real.cos (tang a) * (2 * i + j - η.1) + Real.sin (tang a) * (√3 * j - √3 * η.2) := ⟨_, rfl⟩
  obtain ⟨V, hVV⟩ : ∃ V, V = Real.cos (tang a) * (√3 * j - √3 * η.2) - Real.sin (tang a) * (2 * i + j - η.1) := ⟨_, rfl⟩
  rw [← hUU] at rU; rw [← hVV] at rV
  -- the function of the turn
  have hG : ∀ t, GG (C.rr p) (tang a + t) (ptL idx) η = GG (C.rr p) (tang a) (ptL idx) η + 2 * C.rr p * ((Real.cos t - 1) * U + Real.sin t * V) := fun t => by
    rw [GG_eq, GG_eq, H.l, hUU, hVV, Real.cos_add, Real.sin_add]; simp only [gg]; ring
  obtain ⟨r1, r2, r3⟩ := H.rrg hp
  obtain ⟨ek, uc, ur, vc, vr, Rlo, Rh, eg, w, gm, Rhi, l1, l0, dl, eek, euc, eur, evc, evr, eRlo, eRh, eeg, ew, egm, eRhi, el1, el0, edl, e⟩ := tanA_eq b C a (bias q) (bias qU) (bias qV)
  rw [e] at ht
  rw [ht] at hok
  obtain ⟨k0, efc, edf, cm, m1, m2, T⟩ := tanT_spec hq nG hok
  rw [← ht] at efc edf T
  clear ht hok e
  obtain ⟨k0, kf⟩ := Bool.and_eq_true_iff.1 k0
  obtain ⟨k0, -⟩ := Bool.and_eq_true_iff.1 k0
  obtain ⟨k0, kw⟩ := Bool.and_eq_true_iff.1 k0
  obtain ⟨kU, kR⟩ := Bool.and_eq_true_iff.1 k0
  have kf := Nat.le_of_ble_eq_true kf; have kw := Nat.le_of_ble_eq_true kw; have kR := Nat.blt_eq.mp kR; have kU := Nat.blt_eq.mp kU
  have kU : rngC (bias qU) < 5 *' c0 := lt_of_le_of_lt (by rw [add']; exact Nat.le_add_right _ _) kU
  rw [shl', one_mul] at kR kw
  -- the center
  rw [if_pos kU] at rU
  have ruc : (uc : ℝ) = ((adist (rngC (bias qU)) (5 *' c0) >>' 29 : ℕ) : ℝ) + 1 := by rw [euc, add']; push_cast; rfl
  have rek : (ek : ℝ) = b.eY + C.k0 + 4 := by rw [eek]; simp only [add']; push_cast; rfl
  have rur : (ur : ℝ) = ((rngR (bias qU) >>' 29 : ℕ) : ℝ) + ek := by rw [eur, add']; push_cast; rfl
  have rvr : (vr : ℝ) = ((rngR (bias qV) >>' 29 : ℕ) : ℝ) + ek := by rw [evr, add']; push_cast; rfl
  rw [← evc] at rV
  have rRlo : (Rlo : ℝ) = uc - ur := by rw [eRlo, sub', Nat.cast_sub (by rw [eRlo, sub'] at kR; omega)]
  have rRh : (Rh : ℝ) = uc + ur := by rw [eRh, add', Nat.cast_add]
  have kR' : (2 : ℝ) ^ 27 < Rlo := by exact_mod_cast kR
  have Rlo0 : (0 : ℝ) < Rlo := lt_trans (by norm_num) kR'
  have Rlo0' : 0 < Rlo := by exact_mod_cast Rlo0
  have U1 : (Rlo : ℝ) ≤ -(2 ^ 28 * U) ∧ -(2 ^ 28 * U) ≤ Rh := by
    have := abs_le.1 rU
    rw [rRlo, rRh]; constructor <;> linarith
  have V1 : |2 ^ 28 * V - (if rngC (bias qV) < 5 *' c0 then -1 else 1) * (vc : ℝ)| ≤ (vr : ℝ) := rV.trans (by linarith)
  have V2 : |2 ^ 28 * V| ≤ (vc : ℝ) + vr := by
    have a := abs_le.1 V1
    have : (0 : ℝ) ≤ vc := Nat.cast_nonneg _
    split_ifs at a <;> (rw [abs_le]; constructor <;> linarith)
  obtain ⟨R, ω, p1, p2, p3, p4, p5⟩ := polar (U := 2 ^ 28 * U) (V := 2 ^ 28 * V) (by linarith [U1.1])
  have U0 : 0 < -(2 ^ 28 * U) := Rlo0.trans_le U1.1
  have R1 : (Rlo : ℝ) ≤ R := U1.1.trans p3
  have R0 : 0 < R := Rlo0.trans_le R1
  have w0 : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  have hw2 : (w : ℝ) ≤ 2 ^ 37 := by exact_mod_cast kw
  have q1 : |2 ^ 28 * V / (2 ^ 28 * U)| * 2 ^ 40 ≤ (w : ℝ) := by
    have b1 := dv_ge ((vc +' vr) <<' 40) Rlo0'
    have b2 : (w : ℝ) = (((vc +' vr) <<' 40 /' Rlo : ℕ) : ℝ) + 1 := by rw [ew, add']; push_cast; rfl
    rw [← b2] at b1
    refine le_trans ?_ b1
    rw [abs_div, abs_of_neg (by linarith : 2 ^ 28 * U < 0), shl', add', Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right V2 (by norm_num)) Rlo0 U1.1
  have hw : |ω| * 2 ^ 40 ≤ (w : ℝ) := (mul_le_mul_of_nonneg_right p5 (by norm_num)).trans q1
  have R2 : R ≤ Rhi := by
    have b1 := shr_ge (Rh *' w) 40
    have b2 := shr_ge ((Rh *' w) >>' 40 *' w) 40
    have b3 : (Rhi : ℝ) = Rh + (((Rh *' w) >>' 40 *' w) >>' 40 : ℕ) + 2 := by rw [eRhi]; simp only [add']; push_cast; rfl
    rw [b3]
    rw [mul', Nat.cast_mul] at b1 b2
    generalize ((((Rh * w) >>' 40) *' w) >>' 40 : ℕ) = f2 at *
    generalize (((Rh * w) >>' 40 : ℕ) : ℝ) = f1 at *
    obtain ⟨W, hW⟩ : ∃ W : ℝ, W = w / 2 ^ 40 := ⟨_, rfl⟩
    have W0 : 0 ≤ W := by rw [hW]; positivity
    have W1 : W ≤ 1 := by rw [hW, div_le_one (by norm_num)]; exact hw2.trans (by norm_num)
    rw [mul_div_assoc, ← hW] at b1 b2
    have b4 : |2 ^ 28 * V / (2 ^ 28 * U)| ≤ W := by rw [hW, le_div_iff₀ (by norm_num)]; exact q1
    have b5 : (2 ^ 28 * V / (2 ^ 28 * U)) ^ 2 ≤ W ^ 2 := by rw [← sq_abs]; gcongr
    have b6 : Rh * W ^ 2 ≤ f2 + 2 := by
      have := mul_le_mul_of_nonneg_right b1 W0
      rw [pow_two]; linarith
    have b7 : (0 : ℝ) ≤ Rh * W ^ 2 := by positivity
    calc R ≤ _ := p4
      _ ≤ Rh * (1 + W ^ 2 / 2) := by gcongr; exact U1.2
      _ ≤ _ := by linarith
  -- the inverse of the product of the distances
  obtain ⟨r, hr⟩ : ∃ r, r = 2 ^ 28 * C.rr p := ⟨_, rfl⟩
  have rl1 : (0 : ℝ) < C.rl := by rw [H.rl]; have := (div_pos_iff_of_pos_right (by norm_num)).1 r3; linarith
  have r4 : (C.rl : ℝ) ≤ r := by rw [H.rl, hr]; rw [div_le_iff₀ (by norm_num)] at r1; linarith
  have r5 : r ≤ C.rp := by rw [H.rp, hr]; rw [le_div_iff₀ (by norm_num)] at r2; push_cast; linarith
  have r0 : 0 < r := rl1.trans_le r4
  have rr0 : 0 < C.rr p := by rw [hr] at r0; exact pos_of_mul_pos_right r0 (by norm_num)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = 2 ^ 96 / (r * R) := ⟨_, rfl⟩
  have Λ0 : 0 ≤ Λ := by rw [hΛ]; positivity
  have L : |Λ - ((l0 +' dl : ℕ) : ℝ)| ≤ (dl : ℝ) := by
    have b1 := dv_ge (1 <<' 96) (k := C.rl *' Rlo) (by rw [mul']; exact Nat.mul_pos (by exact_mod_cast rl1) Rlo0')
    have b2 := dv_le (1 <<' 96) (C.rp *' Rhi)
    rw [← el0] at b2
    have e1 : (l1 : ℝ) = ((1 <<' 96 /' (C.rl *' Rlo) : ℕ) : ℝ) + 1 := by rw [el1, add']; push_cast; rfl
    rw [← e1] at b1
    rw [shl', one_mul, mul', Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] at b1 b2
    have b3 : Λ ≤ l1 := by rw [hΛ]; refine le_trans ?_ b1; gcongr
    have b4 : (l0 : ℝ) ≤ Λ := by rw [hΛ]; refine b2.trans ?_; gcongr
    have b5 : (l1 : ℝ) ≤ l0 + 2 * dl := by
      have : l1 ≤ l0 + 2 * dl := by rw [edl]; simp only [add', sub', div']; omega
      exact_mod_cast this
    rw [add', Nat.cast_add, abs_le]; constructor <;> linarith
  -- the numbers of the arc
  obtain ⟨g₀, hg⟩ : ∃ g₀, g₀ = GG (C.rr p) (tang a) (ptL idx) η := ⟨_, rfl⟩
  rw [← hg] at v2
  have ep : P.ev x y (2 * p - 1) / 2 ^ 112 = 2 ^ 28 * (P.ev x y (2 * p - 1) / 2 ^ 140) := by ring
  have G2 : |2 ^ 28 * g₀ - P.ev x y (2 * p - 1) / 2 ^ 112| ≤ (eg : ℝ) := by
    rw [ep, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 28), eeg]
    rw [le_div_iff₀ (by norm_num)] at v2; linarith
  have rgm : (gm : ℝ) = absG (bias q) + eg := by rw [egm, add', Nat.cast_add]
  have eg0 : (0 : ℝ) ≤ eg := Nat.cast_nonneg _
  have G3' : |P.ev x y (2 * p - 1) / 2 ^ 112| ≤ (absG (bias q) : ℝ) := by
    rw [ep, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 28)]
    rw [le_div_iff₀ (by norm_num)] at v1; linarith
  have G3 : |P.ev x y (2 * p - 1) / 2 ^ 112| ≤ (gm : ℝ) := by rw [rgm]; linarith
  have G4 : |2 ^ 28 * g₀| ≤ (gm : ℝ) := by
    have := abs_le.1 G2; have := abs_le.1 G3'
    rw [rgm, abs_le]; constructor <;> linarith
  have o0 : 0 ≤ 2 * (1 - Real.cos ω) := by linarith [Real.cos_le_one ω]
  have o1 : 2 ^ 80 * (2 * (1 - Real.cos ω)) ≤ (w : ℝ) ^ 2 := by
    have b1 := Real.one_sub_sq_div_two_le_cos (x := ω)
    have b2 : (|ω| * 2 ^ 40) ^ 2 ≤ (w : ℝ) ^ 2 := by gcongr
    rw [mul_pow, sq_abs] at b2
    norm_num at b2 ⊢; linarith
  obtain ⟨k, hk⟩ : ∃ k, k = -(2 ^ 28 * g₀ * Λ / 2 ^ 68) + 2 * (1 - Real.cos ω) := ⟨_, rfl⟩
  have K1 : 2 ^ 40 * |k| ≤ (cm : ℝ) := by
    have b1 : |2 ^ 28 * g₀ * Λ| ≤ gm * (((l0 +' dl : ℕ) : ℝ) + dl) := by
      rw [abs_mul, abs_of_nonneg Λ0]
      exact mul_le_mul G4 (by linarith [(abs_le.1 L).2]) Λ0 (Nat.cast_nonneg _)
    refine le_trans ?_ m1
    have b2 : |k| ≤ |2 ^ 28 * g₀ * Λ| / 2 ^ 68 + 2 * (1 - Real.cos ω) := by
      rw [hk]; refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 68), abs_of_nonneg o0]
    generalize |2 ^ 28 * g₀ * Λ| = t1 at *
    generalize (gm : ℝ) * (((l0 +' dl : ℕ) : ℝ) + dl) = t2 at *
    have : (0 : ℝ) ≤ (w : ℝ) ^ 2 := by positivity
    norm_num at b1 b2 o1 ⊢; linarith
  have K2 : |k| ≤ 1 / 8 := by
    have := K1.trans m2
    norm_num at this ⊢; linarith
  have hR : 0 < R / 2 ^ 28 := by positivity
  have eU : U = -(R / 2 ^ 28 * Real.cos ω) := by
    have : U = 2 ^ 28 * U / 2 ^ 28 := by ring
    rw [this, p1]; ring
  have eV : V = -(R / 2 ^ 28 * Real.sin ω) := by
    have : V = 2 ^ 28 * V / 2 ^ 28 := by ring
    rw [this, p2]; ring
  have hq0 : C.rr p * (R / 2 ^ 28) ≠ 0 := (mul_pos rr0 hR).ne'
  have eK : 2 ^ 28 * g₀ * Λ / 2 ^ 68 = g₀ / (C.rr p * (R / 2 ^ 28)) := by
    have := rr0.ne'; have := R0.ne'
    rw [hΛ, hr, div_eq_div_iff (by norm_num) hq0]; field_simp
  obtain ⟨h, h1, h2, h3, h4⟩ := arc_real (r := C.rr p) (R := R / 2 ^ 28) (ω := ω) (g₀ := g₀) (c := k) (G := fun t => GG (C.rr p) (tang a + t) (ptL idx) η) rr0 hR
    (fun t => by
      rw [hG, ← hg, ← eU, ← eV])
    (by rw [hk, eK]) K2
  obtain ⟨n1, n2⟩ := unit_mem'
  have T := T x y p u hp hu hE (2 ^ 28 * g₀) Λ k (2 * (1 - Real.cos ω)) h (2 * Real.pi * 2 ^ 40 / TU) L G2 G3 Λ0 o0 o1 hk K1 h2 h3 n1 n2
  have TU0 : (0 : ℝ) < TU := by rw [TU_eq]; norm_num [NA, STEP]
  have eS : 2 ^ 40 / (2 * Real.pi * 2 ^ 40 / TU) = TU / (2 * Real.pi) := by field_simp
  have pi0 := Real.pi_pos
  have e3 : tang a = 2 * Real.pi * (a * STEP) / TU := by
    rw [tang, TU_eq]
    have h1 : (NA : ℝ) ≠ 0 := by norm_num [NA]
    have h2 : (STEP : ℝ) ≠ 0 := by norm_num [STEP]
    exact step_eq h1 h2
  refine ⟨a * STEP + ω * (2 ^ 40 / (2 * Real.pi * 2 ^ 40 / TU)), h * (2 ^ 40 / (2 * Real.pi * 2 ^ 40 / TU)) ^ 2, ?_, ⟨R / 2 ^ 28, hR.le, ?_⟩, T, ?_, fun α => ?_⟩
  · clear T h4 hG
    have x2 := dv_ge (vc <<' 40) Rlo0'
    have x3 := dv_ge (vr <<' 40) Rlo0'
    have x4 := dv_le (vc <<' 40) Rhi
    have x5 := dv_ge (w *' w *' w) (k := 5 <<' 80) (by rw [shl']; norm_num)
    have x6 : vc <<' 40 /' Rhi ≤ vc <<' 40 /' Rlo := by
      rw [div', div']; exact Nat.div_le_div_left (by exact_mod_cast R1.trans R2) Rlo0'
    obtain ⟨f1, hf1⟩ : ∃ f, f = vc <<' 40 /' Rlo := ⟨_, rfl⟩
    obtain ⟨f2, hf2⟩ : ∃ f, f = vr <<' 40 /' Rlo := ⟨_, rfl⟩
    obtain ⟨f3, hf3⟩ : ∃ f, f = vc <<' 40 /' Rhi := ⟨_, rfl⟩
    obtain ⟨f4, hf4⟩ : ∃ f, f = w *' w *' w /' (5 <<' 80) := ⟨_, rfl⟩
    rw [← hf1] at x2 x6 kf; rw [← hf2] at x3; rw [← hf3] at x4 x6; rw [← hf4] at x5
    rw [← hf1, ← hf2, ← hf3, ← hf4] at edf; rw [← hf1] at efc
    clear hf1 hf2 hf3 hf4
    have x7 : (t.df : ℝ) = f2 + f1 - f3 + f4 + 160 := by
      rw [edf]; simp only [add', sub']; rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_add]; norm_num
    have x8 : (w : ℝ) ^ 3 / (6 * 2 ^ 80) ≤ f4 + 1 := by
      refine le_trans ?_ x5
      rw [shl', mul', mul', Nat.cast_mul, Nat.cast_mul, show (w : ℝ) * w * w = (w : ℝ) ^ 3 by ring, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
      gcongr; norm_num
    rw [shl', Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at x2 x3 x4
    rw [x7, efc]
    have vc0 : (0 : ℝ) ≤ vc := Nat.cast_nonneg _
    have eS' : ((a *' STEP : ℕ) : ℝ) = a * STEP := by rw [mul', Nat.cast_mul]
    clear x5 x7 efc edf eS
    cases hb : Nat.blt (rngC (bias qV)) (5 *' c0)
    · have hb' : ¬ rngC (bias qV) < 5 *' c0 := fun h => by rw [Nat.blt_eq.mpr h] at hb; exact Bool.noConfusion hb
      rw [if_neg hb', one_mul] at V1
      have Z := center_near (ω := -ω) Rlo0 R1 R2 V1 vc0 (by rw [Real.sin_neg, p2]; ring) (by rw [abs_neg]; exact hw) hw2 n1 n2
      rw [cond_false, sub', Nat.cast_sub kf, eS']
      exact fin_real (by refine le_of_eq_of_le (congrArg abs ?_) Z; ring) x2 x3 x4 x8 (sg := -1) (Or.inr ⟨rfl, rfl⟩)
    · have hb' := Nat.blt_eq.mp hb
      rw [if_pos hb'] at V1
      have V1 : |-(2 ^ 28 * V) - vc| ≤ (vr : ℝ) := by rw [← abs_neg]; refine le_of_eq_of_le (congrArg abs ?_) V1; ring
      have Z := center_near (ω := ω) (V := -(2 ^ 28 * V)) Rlo0 R1 R2 V1 vc0 (by rw [p2, neg_neg]) hw hw2 n1 n2
      rw [cond_true, add', Nat.cast_add, eS']
      exact fin_real (by refine le_of_eq_of_le (congrArg abs ?_) Z; ring) x2 x3 x4 x8 (sg := 1) (Or.inl ⟨rfl, rfl⟩)
  · have e4 : rad (a * STEP + ω * (2 ^ 40 / (2 * Real.pi * 2 ^ 40 / TU))) = tang a + ω := by rw [eS, e3, rad]; exact turn_rad TU0 _ _
    rw [e4]
    exact center_eq H.l (eU ▸ hUU.symm) (eV ▸ hVV.symm)
  · rw [eS]; exact tau_lt h1 TU0
  · have h4 := h4 (rad α - tang a)
    rw [add_sub_cancel] at h4
    rw [h4, eS]
    refine exists_congr fun m => ?_
    rw [e3, rad, turn_eq TU0]
    exact (mul_le_mul_iff_left₀ (pow_pos (div_pos TU0 (by linarith)) 2)).symm
end
end SigmaFifteen.NF
