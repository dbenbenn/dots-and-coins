import Solutions.Sigma15.NumGeo5
import Mathlib.Analysis.Real.Pi.Bounds
/-!
# From the numbers of the code to `G` and `V`
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open SigmaFourteen Arcs Pol

theorem shr_le (a k : ℕ) : ((a >>' k : ℕ) : ℝ) ≤ a / 2 ^ k := by
  rw [shr', le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self a (2 ^ k)
theorem shr_ge (a k : ℕ) : (a : ℝ) / 2 ^ k ≤ ((a >>' k : ℕ) : ℝ) + 1 := by
  rw [shr', div_le_iff₀ (by positivity)]
  have h := (Nat.lt_div_mul_add (a := a) (b := 2 ^ k) (by positivity)).le
  rw [← Nat.succ_mul] at h
  exact_mod_cast h

section
variable {a : ℕ} {P : Pol} (h : Rq a P) (hP : P.n1 < 2 ^ 157) {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1)
include h hP hx hy hz
theorem rng_ev : ((rngC (bias a) : ℝ) - 5 * c0) - rngR (bias a) ≤ 2 * P.ev x y z ∧ 2 * P.ev x y z ≤ ((rngC (bias a) : ℝ) - 5 * c0) + rngR (bias a) := by
  have e1 : ((rngC (bias a) : ℤ) : ℝ) = ((2 * P.b + P.xx + P.yy + P.zz + 5 * c0 : ℤ) : ℝ) := by rw [rngC_eq h hP]
  have e2 : ((rngR (bias a) : ℤ) : ℝ) = ((2 * (P.s1 + P.s2) - (|P.xx| + |P.yy| + |P.zz|) : ℤ) : ℝ) := by rw [rngR_eq h hP]
  have r := abs_le.1 (ev_range hx hy hz P)
  rw [Int.cast_natCast] at e1 e2
  rw [e1, e2]; push_cast at r ⊢
  generalize (c0 : ℝ) = c at *
  constructor <;> linarith
theorem absG_ge : |P.ev x y z / 2 ^ 140| ≤ (absG (bias a) : ℝ) / 2 ^ 28 := by
  obtain ⟨r1, r2⟩ := rng_ev h hP hx hy hz
  have e0 : absG (bias a) = (adist (rngC (bias a)) (5 *' c0) +' rngR (bias a)) >>' 113 + 1 := rfl
  have e := shr_ge (adist (rngC (bias a)) (5 *' c0) +' rngR (bias a)) 113
  have d : ((adist (rngC (bias a)) (5 *' c0) : ℤ) : ℝ) = ((|((rngC (bias a) : ℕ) : ℤ) - ((5 *' c0 : ℕ) : ℤ)| : ℤ) : ℝ) := by rw [geo_adist_cast]
  rw [mul', Int.cast_natCast] at d; push_cast at d
  rw [add', mul', Nat.cast_add, d] at e
  rw [e0, add', mul', Nat.cast_add, Nat.cast_one, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 140), show (2 : ℝ) ^ 140 = 2 ^ 112 * 2 ^ 28 by norm_num, ← div_div]
  refine div_le_div_of_nonneg_right (le_trans ?_ e) (by norm_num)
  have : |2 * P.ev x y z| ≤ |(rngC (bias a) : ℝ) - 5 * c0| + rngR (bias a) := by
    generalize (c0 : ℝ) = c at *
    have := le_abs_self ((rngC (bias a) : ℝ) - 5 * c); have := neg_abs_le ((rngC (bias a) : ℝ) - 5 * c)
    rw [abs_le]; constructor <;> linarith
  rw [abs_mul, abs_two] at this
  rw [show (2 : ℝ) ^ 113 = 2 * 2 ^ 112 by norm_num, ← div_div]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  linarith
end

theorem errG_ge (b : Box) (C : Cell) (t g : ℕ) :
    (errA b C t : ℝ) / 2 ^ 28 + b.eY / 2 ^ 28 * (7 + 2 * ((g : ℝ) / 2 ^ 28 + errA b C t / 2 ^ 28)) ≤ (errG b C t g : ℝ) / 2 ^ 28 := by
  have e : errG b C t g = errA b C t + up (b.eY *' (1879048192 +' 2 *' (g +' errA b C t))) := rfl
  have := up_ge (b.eY *' (1879048192 +' 2 *' (g +' errA b C t)))
  rw [e, Nat.cast_add, add_div]
  refine add_le_add_right (le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right this (by norm_num))) _
  simp only [add', mul']; push_cast; ring

/-- `|X + l|` from the equation of the disk -/
theorem w_le {w S : ℝ} (hS : 0 ≤ S) (h : w ^ 2 ≤ S + 1 / 16 + 2.44 * w) : 2 * w ≤ 6.5 + 2 * S := by
  by_contra hc
  nlinarith
theorem w_le' {w S : ℝ} (hS : S ≤ 0) (h : w ^ 2 ≤ S + 2.44 * w) : w ≤ 2.44 := by
  by_contra hc
  nlinarith

section
variable {b : Box} {C : Cell} {idx : ℕ} {η : PQ} {x y : ℝ} {Px Py Pq : Pol} {rc rho : ℕ} {i j : ℤ}
/-- `G` at the point against `G` at its model `Y`: the four inequalities used below; `v` is the value of the packed polynomial. -/
theorem Ctx.near' (H : Ctx b C idx η x y Px Py Pq rc rho i j) {c s : ℤ} {α : ℝ} (hc : |c| ≤ 2 ^ 28) (hs : |s| ≤ 2 ^ 28)
    (hc' : |(c : ℝ) / 2 ^ 28 - Real.cos α| ≤ 1 / 2 ^ 28) (hs' : |(s : ℝ) / 2 ^ 28 - Real.sin α| ≤ 1 / 2 ^ 28) {Θ : Pol} {t : ℕ} (hθ : Θ.s2 = 0) (ht : Θ.n1 ≤ t) (ht2 : t ≤ 2 ^ 29)
    {p v : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hv : v = (pG rc rho (pT ((2 * i + j) * 2 ^ 28) (j * S3) (ptN idx) rc rho Px Py) Θ (pU ((2 * i + j) * 2 ^ 28) (j * S3) c s Px Py) (pV ((2 * i + j) * 2 ^ 28) (j * S3) c s Px Py)).ev x y (2 * p - 1) / 2 ^ 140) :
    ∃ w gY, 0 ≤ w ∧ |gY - v| ≤ (errA b C t : ℝ) / 2 ^ 28 + b.eY / 2 ^ 28 * (rho / 2 ^ 28) ∧ |GG (C.rr p) (α + Θ.ev x y (2 * p - 1) / 2 ^ 28) (ptL idx) η - gY| ≤ 2 * (b.eY / 2 ^ 28 * w) ∧
      w ^ 2 ≤ gY + 2.44 * w ∧ w ^ 2 ≤ GG (C.rr p) (α + Θ.ev x y (2 * p - 1) / 2 ^ 28) (ptL idx) η + 2.44 * w ∧
      ∀ L, 0 ≤ L → (ptN idx : ℝ) ≤ L ^ 2 → w ≤ C.rr p + L := by
  have A := H.approx_G hc hs hc' hs' hθ ht ht2 hp
  obtain ⟨w, w0, w1, w2, w3, w4⟩ := gg_shift (r := C.rr p) (l₁ := 2 * i + j) (l₂ := √3 * j) (Real.cos_sq_add_sin_sq (α + Θ.ev x y (2 * p - 1) / 2 ^ 28)) (by positivity)
    (H.ptY (2 * p - 1)) (H.nY _) ((H.nq).trans (by norm_num))
  rw [GG_eq, H.l]
  have hN : (ptN idx : ℝ) = (2 * i + j) ^ 2 + (√3 * j) ^ 2 := by
    have := congrArg (Int.cast (R := ℝ)) H.N
    rw [mul_pow, sq3]; push_cast at this; exact this
  exact ⟨w, _, w0, hv ▸ A, w1, w2, w3, fun L hL h => w4 L ((H.rrg hp).2.2.le.trans (H.rrg hp).1) hL (hN ▸ h)⟩

/-- the same with half the error of the point -/
theorem Ctx.near (H : Ctx b C idx η x y Px Py Pq rc rho i j) {c s : ℤ} {α : ℝ} (hc : |c| ≤ 2 ^ 28) (hs : |s| ≤ 2 ^ 28)
    (hc' : |(c : ℝ) / 2 ^ 28 - Real.cos α| ≤ 1 / 2 ^ 28) (hs' : |(s : ℝ) / 2 ^ 28 - Real.sin α| ≤ 1 / 2 ^ 28) {Θ : Pol} {t : ℕ} (hθ : Θ.s2 = 0) (ht : Θ.n1 ≤ t) (ht2 : t ≤ 2 ^ 29)
    {p v : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hv : v = (pG rc rho (pT ((2 * i + j) * 2 ^ 28) (j * S3) (ptN idx) rc rho Px Py) Θ (pU ((2 * i + j) * 2 ^ 28) (j * S3) c s Px Py) (pV ((2 * i + j) * 2 ^ 28) (j * S3) c s Px Py)).ev x y (2 * p - 1) / 2 ^ 140) :
    ∃ w gY, 0 ≤ w ∧ |gY - v| ≤ (errA b C t : ℝ) / 2 ^ 28 + b.eY / 2 ^ 28 / 2 ∧ |GG (C.rr p) (α + Θ.ev x y (2 * p - 1) / 2 ^ 28) (ptL idx) η - gY| ≤ 2 * (b.eY / 2 ^ 28 * w) ∧
      w ^ 2 ≤ gY + 2.44 * w ∧ w ^ 2 ≤ GG (C.rr p) (α + Θ.ev x y (2 * p - 1) / 2 ^ 28) (ptL idx) η + 2.44 * w := by
  obtain ⟨w, gY, w0, w1, w2, w3, w4, -⟩ := H.near' hc hs hc' hs' hθ ht ht2 hp hv
  refine ⟨w, gY, w0, w1.trans ?_, w2, w3, w4⟩
  have : (rho : ℝ) / 2 ^ 28 ≤ 1 / 2 := by
    have : (rho : ℝ) ≤ 2 ^ 27 := by exact_mod_cast H.rho2
    rw [div_le_iff₀ (by norm_num)]; linarith
  have : (b.eY : ℝ) / 2 ^ 28 * (rho / 2 ^ 28) ≤ b.eY / 2 ^ 28 * (1 / 2) := mul_le_mul_of_nonneg_left this (by positivity)
  linarith
/-- the error of `errN` -/
theorem Ctx.errN_ge (H : Ctx b C idx η x y Px Py Pq rc rho i j) {t g : ℕ} {w p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (h1 : 2 * w ≤ 6.5 + 2 * ((g : ℝ) / 2 ^ 28 + errA b C t / 2 ^ 28))
    (h2 : ∀ L, 0 ≤ L → (ptN idx : ℝ) ≤ L ^ 2 → w ≤ C.rr p + L) :
    (errA b C t : ℝ) / 2 ^ 28 + b.eY / 2 ^ 28 * (rho / 2 ^ 28) + 2 * (b.eY / 2 ^ 28 * w) ≤ (errN b C (ptN idx) t g : ℝ) / 2 ^ 28 := by
  have hr2 : (rho : ℝ) / 2 ^ 28 ≤ 1 / 2 := by
    have : (rho : ℝ) ≤ 2 ^ 27 := by exact_mod_cast H.rho2
    rw [div_le_iff₀ (by norm_num)]; linarith
  have he : (0 : ℝ) ≤ b.eY / 2 ^ 28 := by positivity
  have old : (errA b C t : ℝ) / 2 ^ 28 + b.eY / 2 ^ 28 * (rho / 2 ^ 28) + 2 * (b.eY / 2 ^ 28 * w) ≤ (errG b C t g : ℝ) / 2 ^ 28 := by
    refine le_trans ?_ (errG_ge b C t g)
    have := mul_le_mul_of_nonneg_left (add_le_add hr2 h1) he
    linarith
  unfold errN
  cases h4 : Nat.ble (ptN idx) 4
  · exact old
  have h4 := Nat.le_of_ble_eq_true h4
  rw [cond_true]; beta_reduce
  obtain ⟨q, hq⟩ : ∃ q, q = cond (Nat.beq (ptN idx) 0) 0 1073741824 := ⟨_, rfl⟩
  have hw : 2 * w + rho / 2 ^ 28 ≤ ((q +' 2 *' C.rp +' C.rho : ℕ) : ℝ) / 2 ^ 28 := by
    have r2 := (H.rrg hp).2.1
    have e1 : ((q +' 2 *' C.rp +' C.rho : ℕ) : ℝ) / 2 ^ 28 = q / 2 ^ 28 + 2 * ((rc + rho : ℝ) / 2 ^ 28) + rho / 2 ^ 28 := by
      rw [H.rp, H.crho]; simp only [add', mul']; push_cast; ring
    rw [e1]
    cases h0 : Nat.beq (ptN idx) 0
    · have := h2 2 (by norm_num) (by norm_num; exact_mod_cast h4)
      rw [h0, cond_false] at hq
      rw [hq]; norm_num at this r2 ⊢; linarith
    · have h0 : ptN idx = 0 := Nat.eq_of_beq_eq_true h0
      have k1 := h2 0 le_rfl (by rw [h0]; simp)
      have k2 : (0 : ℝ) ≤ (q : ℝ) / 2 ^ 28 := by positivity
      linarith
  rw [← hq]
  generalize q +' 2 *' C.rp +' C.rho = k at *
  cases Nat.ble k 1879048192
  · exact old
  rw [cond_true]
  have u := up_ge (b.eY *' k)
  rw [add', Nat.cast_add, add_div, add_assoc]
  refine add_le_add_right (le_trans ?_ (div_le_div_of_nonneg_right u (by norm_num))) _
  have := mul_le_mul_of_nonneg_left hw he
  rw [mul']; push_cast
  rw [show (b.eY : ℝ) * k / 2 ^ 28 / 2 ^ 28 = b.eY / 2 ^ 28 * (k / 2 ^ 28) by ring]; linarith

/-- the slope: `V` changes by at most `|l - y|` per radian -/
theorem VV_lip {l y : PQ} {M : ℝ} (hM : 0 ≤ M) (h : (l.1 - y.1) ^ 2 + (√3 * l.2 - √3 * y.2) ^ 2 ≤ M ^ 2) (α β : ℝ) : |VV α l y - VV β l y| ≤ |α - β| * M := by
  have e : VV α l y - VV β l y = (Real.cos α - Real.cos β) * (√3 * l.2 - √3 * y.2) + -(Real.sin α - Real.sin β) * (l.1 - y.1) := by rw [VV_eq, VV_eq]; ring
  rw [e]
  refine cs2 (abs_nonneg _) hM ?_ (by rw [add_comm]; exact h)
  have h1 := Real.one_sub_sq_div_two_le_cos (x := α - β)
  rw [Real.cos_sub] at h1
  rw [sq_abs]
  linarith [Real.cos_sq_add_sin_sq α, Real.cos_sq_add_sin_sq β]

theorem slope_eq (b : Box) (C : Cell) (sg t V : ℕ) : ∃ D, D = cond (Nat.beq sg 1) (lane V 0 -' c0) (c0 -' lane V 0) ∧
    slope b C sg t V = (D >>' 28) - (b.a1 + b.a2 + b.eY + (C.Rp * t) >>' 28 + C.k0) := by
  unfold slope
  generalize c0 = k
  generalize lane V 0 = L
  exact ⟨_, rfl, rfl⟩
theorem signed {sg L k D : ℕ} (hsg : sg ≤ 1) (hD : D = cond (Nat.beq sg 1) (L -' k) (k -' L)) (h : 1 ≤ D) {B : ℤ} (hL : (L : ℤ) = B + k) : (D : ℤ) = (if sg = 1 then 1 else -1) * B := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hsg with rfl | rfl
  · have e : D = k - L := hD
    rw [if_neg (by norm_num)]; omega
  · have e : D = L - k := hD
    rw [if_pos rfl]; omega

/-- **What a positive slope of the code says** -/
theorem Ctx.slope_ge (H : Ctx b C idx η x y Px Py Pq rc rho i j) {c s : ℤ} {α : ℝ} (hc : |c| ≤ 2 ^ 28) (hs : |s| ≤ 2 ^ 28)
    (hc' : |(c : ℝ) / 2 ^ 28 - Real.cos α| ≤ 1 / 2 ^ 28) (hs' : |(s : ℝ) / 2 ^ 28 - Real.sin α| ≤ 1 / 2 ^ 28) {V sg t : ℕ} (hsg : sg ≤ 1)
    (hV : Rq V (pV ((2 * i + j) * 2 ^ 28) (j * S3) c s Px Py)) (h1 : 1 ≤ slope b C sg t (bias V)) :
    (slope b C sg t (bias V) : ℝ) / 2 ^ 28 + C.Rp / 2 ^ 28 * (t / 2 ^ 28) ≤ (if sg = 1 then 1 else -1) * VV α (ptL idx) η := by
  have L := lane0 hV (H.n1_V hc hs)
  have A := abs_le.1 (H.approx_V hc hs hc' hs')
  set V' := pV ((2 * i + j) * 2 ^ 28) (j * S3) c s Px Py
  obtain ⟨D, hD, es⟩ := slope_eq b C sg t (bias V)
  have e1 : (slope b C sg t (bias V) : ℝ) = ((D >>' 28 : ℕ) : ℝ) - (b.a1 + b.a2 + b.eY + (((C.Rp * t) >>' 28 : ℕ) : ℝ) + C.k0) := by
    rw [es] at h1 ⊢; rw [Nat.cast_sub (by omega)]; push_cast; rfl
  have q1 := shr_le D 28
  have q2 := shr_ge (C.Rp * t) 28
  have Dp : 1 ≤ D := by
    by_contra h; have h0 : D = 0 := by omega
    rw [es, h0, shr', Nat.zero_div, Nat.zero_sub] at h1; omega
  have e2 : (D : ℝ) = (if sg = 1 then 1 else -1) * V'.b := by
    have := signed hsg hD Dp L
    have e : ((D : ℤ) : ℝ) = (((if sg = 1 then 1 else -1) * V'.b : ℤ) : ℝ) := by rw [this]
    rw [Int.cast_natCast] at e; rw [e]; push_cast; rfl
  have q3 : (D : ℝ) / 2 ^ 56 - ((b.a1 : ℝ) + b.a2 + b.eY + C.k0 - 2) / 2 ^ 28 ≤ (if sg = 1 then 1 else -1) * VV α (ptL idx) η := by
    rw [e2]; split_ifs
    · linarith
    · rw [show (-1 : ℝ) * V'.b / 2 ^ 56 = -(V'.b / 2 ^ 56) by ring]; linarith
  refine le_trans ?_ q3
  rw [e1]
  push_cast at q2
  norm_num at q1 q2 ⊢
  linarith
end

/-! ### The hint of an end -/
def thPol (h : ℕ) : Pol := ⟨(fld h 13 : ℤ) - h0, (fld h 41 : ℤ) - h0, (fld h 69 : ℤ) - h0, (fld h 97 : ℤ) - h0, 0, 0, 0, 0, 0, 0⟩
theorem thP_rep (h : ℕ) : Rq (thP h) (thPol h) := by
  have a : ∀ m0 m1 m2 m3 : ℕ, Rq (m0 +' m1 <<' 1120 +' m2 <<' 1280 +' m3 <<' 1600) ⟨m0, m1, m2, m3, 0, 0, 0, 0, 0, 0⟩ := fun m0 m1 m2 m3 => by
    have e : ((m0 + m1 * 2 ^ 1120 + m2 * 2 ^ 1280 + m3 * 2 ^ 1600 : ℕ) : ℤ) = (⟨m0, m1, m2, m3, 0, 0, 0, 0, 0, 0⟩ : Pol).enc := by
      rw [enc_eq, encT, show 2 ^ 1600 = (2 ^ 160) ^ 10 by rw [← pow_mul], show 2 ^ 1280 = (2 ^ 160) ^ 8 by rw [← pow_mul], show 2 ^ 1120 = (2 ^ 160) ^ 7 by rw [← pow_mul]]; push_cast; ring
    simp only [add', shl']; unfold Rq; rw [e]
  have lt : h0 +' h0 <<' 1120 +' h0 <<' 1280 +' h0 <<' 1600 < PM := by
    simp only [add', shl']
    rw [PM_eq, show 2 ^ 1600 = (2 ^ 160) ^ 10 by rw [← pow_mul], show 2 ^ 1280 = (2 ^ 160) ^ 8 by rw [← pow_mul], show 2 ^ 1120 = (2 ^ 160) ^ 7 by rw [← pow_mul]]
    have hh : h0 * 4 < 2 ^ 160 := by norm_num [h0]
    generalize 2 ^ 160 = T at *
    generalize h0 = m at *
    have h1 : 1 ≤ T := by omega
    have p7 : T ^ 7 ≤ T ^ 10 := Nat.pow_le_pow_right h1 (by norm_num)
    have p8 : T ^ 8 ≤ T ^ 10 := Nat.pow_le_pow_right h1 (by norm_num)
    have p0 : 1 ≤ T ^ 10 := Nat.one_le_pow _ _ h1
    have p11 : T ^ 11 ≤ T ^ 21 := Nat.pow_le_pow_right h1 (by norm_num)
    calc _ ≤ m * T ^ 10 + m * T ^ 10 + m * T ^ 10 + m * T ^ 10 := by gcongr; nlinarith
      _ = (m * 4) * T ^ 10 := by ring
      _ < T * T ^ 10 := by gcongr
      _ = T ^ 11 := by ring
      _ ≤ _ := p11
  refine ((a _ _ _ _).add (Rep.neg ⟨lt, a h0 h0 h0 h0⟩)).congr ?_
  simp [thPol, add, neg_def, sub_eq_add_neg]
theorem thPol_s2 (h : ℕ) : (thPol h).s2 = 0 := by simp [s2, thPol]
theorem thPol_n1 (h : ℕ) : (thPol h).n1 = thT h := by
  simp only [thT, add']; push_cast; rw [geo_adist_cast, geo_adist_cast, geo_adist_cast, geo_adist_cast, n1, thPol_s2]; simp only [s1, thPol]; ring
theorem thT_le (h : ℕ) : thT h ≤ 2 ^ 29 := by
  have k : ∀ k, adist (fld h k) h0 ≤ 2 ^ 27 := fun k => by
    have : fld h k < 268435456 := Nat.mod_lt _ (by norm_num)
    simp only [adist, h0, add', sub']; omega
  have := k 13; have := k 41; have := k 69; have := k 97
  simp only [thT, add']; omega

theorem TU_eq : (TU : ℝ) = NA * STEP := by rw [TU, mul', Nat.cast_mul]
/-- radians per unit, times `2 ^ 40` -/
theorem unit_mem : 1 ≤ 2 * Real.pi * 2 ^ 40 / TU ∧ 2 * Real.pi * 2 ^ 40 / TU ≤ 1 + 1 / 2 ^ 32 := by
  have h1 := Real.pi_gt_d20; have h2 := Real.pi_lt_d20
  have e : (TU : ℝ) = 6908435303424 := by rw [TU_eq]; norm_num [NA, STEP]
  rw [e]; constructor
  · rw [le_div_iff₀ (by norm_num)]; norm_num at h1 h2 ⊢; linarith
  · rw [div_le_iff₀ (by norm_num)]; norm_num at h1 h2 ⊢; linarith
theorem rad_posE (h : ℕ) (x y p : ℝ) : rad (posE h x y p) = tang (h % 8192) + 2 * Real.pi * 2 ^ 40 / TU * ((thPol h).ev x y (2 * p - 1) / 2 ^ 28) := by
  have e : (thPol h).ev x y (2 * p - 1) = ((fld h 13 : ℝ) - h0) + ((fld h 41 : ℝ) - h0) * x + ((fld h 69 : ℝ) - h0) * y + ((fld h 97 : ℝ) - h0) * (2 * p - 1) := by
    simp only [ev, thPol]; push_cast; ring
  have h1 : (NA : ℝ) ≠ 0 := by norm_num [NA]
  have h2 : (STEP : ℝ) ≠ 0 := by norm_num [STEP]
  rw [e, rad, posE, TU_eq, tang]
  generalize (NA : ℝ) = n at *
  generalize (STEP : ℝ) = m at *
  field_simp
  ring

/-- the deviation in units -/
theorem devK_spec {rl Rp tot v e : ℕ} (h : 1 ≤ devK rl Rp tot v e) : ∃ d d0 v' : ℕ, devK rl Rp tot v e = d * 4096 + e ∧ d ≤ 2 * d0 ∧ 1 ≤ v' ∧
    (v' : ℝ) + Rp * (2 * d0) / 2 ^ 28 ≤ v ∧ (tot : ℝ) / 2 ^ 28 ≤ 2 * (rl / 2 ^ 28) * (v' / 2 ^ 28) * (d / 2 ^ 28) := by
  obtain ⟨d0, hd0⟩ : ∃ d0, d0 = (tot <<' 28) /' ((2 *' rl *' v) >>' 28 +' 1) +' 1 := ⟨_, rfl⟩
  obtain ⟨v', hv'⟩ : ∃ v', v' = v -' ((Rp *' (2 *' d0)) >>' 28 +' 1) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = (tot <<' 28) /' ((2 *' rl *' v') >>' 28) +' 1 := ⟨_, rfl⟩
  have e0 : devK rl Rp tot v e = cond (Nat.ble d (2 *' d0) && Nat.ble 1 ((2 *' rl *' v') >>' 28)) (d *' 4096 +' e) 0 := by rw [hd, hv', hd0]; rfl
  rw [e0] at h ⊢
  cases hb : (Nat.ble d (2 *' d0) && Nat.ble 1 ((2 *' rl *' v') >>' 28))
  · rw [hb] at h; simp at h
  obtain ⟨b1, b2⟩ := Bool.and_eq_true_iff.1 hb
  have b1 := Nat.le_of_ble_eq_true b1; have b2 := Nat.le_of_ble_eq_true b2
  have bv : 1 ≤ v' := by
    rcases Nat.eq_zero_or_pos v' with h | h
    · rw [h, mul', Nat.mul_zero, shr', Nat.zero_div] at b2; omega
    · exact h
  refine ⟨d, d0, v', rfl, b1, bv, ?_, ?_⟩
  · have q := shr_ge (Rp *' (2 *' d0)) 28
    have : v' + ((Rp *' (2 *' d0)) >>' 28 + 1) ≤ v := by simp only [sub', add'] at hv'; omega
    have : (v' : ℝ) + (((Rp *' (2 *' d0)) >>' 28 : ℕ) + 1) ≤ v := by exact_mod_cast this
    simp only [mul'] at q this; push_cast at q; linarith
  · have q := shr_le (2 *' rl *' v') 28
    set Q := (2 *' rl *' v') >>' 28 with hQ
    have Q1 : 1 ≤ Q := b2
    have k : tot * 2 ^ 28 ≤ d * Q := by
      rw [hd, shl', div', add', add_mul, one_mul]
      exact (Nat.lt_div_mul_add (by omega)).le
    have k' : (tot : ℝ) * 2 ^ 28 ≤ d * Q := by exact_mod_cast k
    simp only [mul'] at q; push_cast at q
    have k2 : (d : ℝ) * Q ≤ d * (2 * rl * v' / 2 ^ 28) := mul_le_mul_of_nonneg_left q (by positivity)
    norm_num at k' k2 ⊢
    linarith
end SigmaFifteen.Num
