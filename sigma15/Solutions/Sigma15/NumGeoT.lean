import Solutions.Sigma15.NumGeo7
/-!
# The tests on a box, at one point
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open MeasureTheory SigmaFourteen Pol Arcs

variable {tab : ℕ} {b : Box} {C : Cell} {idx : ℕ} {η : PQ} {x y : ℝ} {Px Py Pq : Pol} {rc rho : ℕ} {i j : ℤ}
theorem nonneg_e (b : Box) : 0 ≤ (b.eY : ℝ) / 2 ^ 28 := by positivity

/-- **A regular end**: near the position of the hint there is an angle at which the circle crosses the boundary of the disk, outwards for `sg = 1`, inwards for `sg = 0`. -/
theorem Ctx.endK_pt (H : Ctx b C idx η x y Px Py Pq rc rho i j) (ht : TabOK tab) {sg h : ℕ} (hsg : sg ≤ 1)
    (hk : 1 ≤ endK tab b C (ptX idx) (ptJ idx) (ptN idx) sg h) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∃ α, |α - rad (posE h x y p)| ≤ rad (endK tab b C (ptX idx) (ptJ idx) (ptN idx) sg h) ∧ GG (C.rr p) α (ptL idx) η = 0 ∧
      (sg = 1 → 0 < VV α (ptL idx) η) ∧ (sg = 0 → VV α (ptL idx) η < 0) := by
  have hx := H.hx; have hy := H.hy
  obtain ⟨c, s, t1, t2, hc, hs, hc', hs'⟩ := trig ht (h % 8192)
  have rG := gP_rep (N := ptN idx) H.Yx H.Yy H.NYx H.NYy H.X H.J t1 t2 H.R H.R2 (thP_rep h)
  have rV := gV_rep H.NYx H.NYy H.X H.J t1 t2
  have hn : (thPol h).n1 ≤ thT h := (thPol_n1 h).le
  have nG := H.n1_G hc hs hn (thT_le h)
  have ab := absG_ge rG nG hx hy (two_sub_one hp)
  obtain ⟨w, gY, w0, w1, w2, w3, -, wl⟩ := H.near' hc hs hc' hs' (thPol_s2 h) hn (thT_le h) hp rfl
  have e0 : endK tab b C (ptX idx) (ptJ idx) (ptN idx) sg h =
      devK C.rl C.Rp (absG (bias (gP b C (ptX idx) (ptJ idx) (ptN idx) (cosR (entry tab (h % 8192))) (sinR (entry tab (h % 8192))) (thP h))) +
        errN b C (ptN idx) (thT h) (absG (bias (gP b C (ptX idx) (ptJ idx) (ptN idx) (cosR (entry tab (h % 8192))) (sinR (entry tab (h % 8192))) (thP h)))))
        (slope b C sg (thT h) (bias (gV b (ptX idx) (ptJ idx) (cosR (entry tab (h % 8192))) (sinR (entry tab (h % 8192)))))) (thT h / 2 ^ 19 + 2) := by
    simp only [endK, endKaux, shr', add', mod']
  generalize absG (bias (gP b C (ptX idx) (ptJ idx) (ptN idx) (cosR (entry tab (h % 8192))) (sinR (entry tab (h % 8192))) (thP h))) = g at *
  generalize (pG rc rho (pT ((2 * i + j) * 2 ^ 28) (j * S3) (ptN idx) rc rho Px Py) (thPol h) (pU ((2 * i + j) * 2 ^ 28) (j * S3) c s Px Py) (pV ((2 * i + j) * 2 ^ 28) (j * S3) c s Px Py)).ev x y (2 * p - 1) / 2 ^ 140 = v at *
  rw [e0] at hk ⊢
  obtain ⟨d, d0, v', hd, hd2, hv4, hv, htot⟩ := devK_spec hk
  rw [hd]
  have sl1 : 1 ≤ slope b C sg (thT h) (bias (gV b (ptX idx) (ptJ idx) (cosR (entry tab (h % 8192))) (sinR (entry tab (h % 8192))))) := by
    have : (0 : ℝ) ≤ C.Rp * (2 * d0) / 2 ^ 28 := by positivity
    have : v' ≤ slope b C sg (thT h) (bias (gV b (ptX idx) (ptJ idx) (cosR (entry tab (h % 8192))) (sinR (entry tab (h % 8192))))) := by
      refine Nat.cast_le (α := ℝ).1 ?_
      linarith
    omega
  have S := H.slope_ge hc hs hc' hs' hsg rV sl1
  generalize slope b C sg (thT h) (bias (gV b (ptX idx) (ptJ idx) (cosR (entry tab (h % 8192))) (sinR (entry tab (h % 8192))))) = sl at *
  have a3 : (|(thPol h).b| + (thPol h).s1 + (thPol h).s2 : ℤ) ≤ ((thT h : ℤ) : ℝ) := Int.cast_le.2 hn
  generalize thT h = t at *
  set sig : ℝ := if sg = 1 then 1 else -1 with hsig
  have sig2 : sig * sig = 1 := by rw [hsig]; split_ifs <;> norm_num
  have sigA : |sig| = 1 := by rw [hsig]; split_ifs <;> norm_num
  -- the value at the angle of the hint
  set am := tang (h % 8192) + (thPol h).ev x y (2 * p - 1) / 2 ^ 28 with ham
  have he := nonneg_e b; have he1 := H.e16
  have hG1 : |GG (C.rr p) am (ptL idx) η| ≤ ((g + errN b C (ptN idx) t g : ℕ) : ℝ) / 2 ^ 28 := by
    have a1 := abs_le.1 ab; have a2 := abs_le.1 w1
    have g0 : (0 : ℝ) ≤ (g : ℝ) / 2 ^ 28 := by positivity
    have E0 : (0 : ℝ) ≤ (errA b C t : ℝ) / 2 ^ 28 := by positivity
    have r16 : (b.eY : ℝ) / 2 ^ 28 * (rho / 2 ^ 28) ≤ 1 / 16 := by
      have : (rho : ℝ) / 2 ^ 28 ≤ 1 := by
        have : (rho : ℝ) ≤ 2 ^ 27 := by exact_mod_cast H.rho2
        rw [div_le_iff₀ (by norm_num)]; linarith
      exact (mul_le_of_le_one_right he this).trans he1
    have E := H.errN_ge (t := t) (g := g) hp (w_le (w := w) (S := (g : ℝ) / 2 ^ 28 + errA b C t / 2 ^ 28) (by positivity) (by linarith)) wl
    have a3 := abs_le.1 w2
    rw [Nat.cast_add, add_div, abs_le]; constructor <;> linarith
  have hθt : |(thPol h).ev x y (2 * p - 1) / 2 ^ 28| ≤ (t : ℝ) / 2 ^ 28 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 28)]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    have a1 := lin_le hx hy (two_sub_one hp) (thPol h); have a2 := quad_le hx hy (two_sub_one hp) (thPol h)
    rw [ev_eq]; push_cast at a3
    exact (abs_add_three _ _ _).trans (by linarith)
  have hd2' : (d : ℝ) ≤ 2 * d0 := by exact_mod_cast hd2
  have Rp0 : (0 : ℝ) ≤ (C.Rp : ℝ) / 2 ^ 28 := by positivity
  have hRp : (C.Rp : ℝ) / 2 ^ 28 = (rc + rho : ℝ) / 2 ^ 28 + 3.5 := by rw [H.Rp]; push_cast; norm_num [add_div]
  have hly : ((ptL idx).1 - η.1) ^ 2 + (√3 * (ptL idx).2 - √3 * η.2) ^ 2 ≤ ((C.Rp : ℝ) / 2 ^ 28) ^ 2 := by
    rw [H.l]; refine (H.ly).trans ?_
    rw [hRp]; gcongr; norm_num
  -- the slope nearby
  have hV : ∀ β ∈ Set.Icc (am - d / 2 ^ 28) (am + d / 2 ^ 28), (v' : ℝ) / 2 ^ 28 ≤ sig * VV β (ptL idx) η := by
    intro β hβ
    have k1 : |β - tang (h % 8192)| ≤ (2 * d0 + t) / 2 ^ 28 := by
      have := abs_le.1 hθt
      have : (d : ℝ) / 2 ^ 28 ≤ 2 * d0 / 2 ^ 28 := by gcongr
      rw [add_div, abs_le]; constructor <;> linarith [hβ.1, hβ.2]
    have k2 := (VV_lip Rp0 hly β (tang (h % 8192))).trans (mul_le_mul_of_nonneg_right k1 Rp0)
    have k3 : |sig * (VV β (ptL idx) η - VV (tang (h % 8192)) (ptL idx) η)| ≤ (2 * d0 + t) / 2 ^ 28 * ((C.Rp : ℝ) / 2 ^ 28) := by rw [abs_mul, sigA, one_mul]; exact k2
    have k4 := (abs_le.1 k3).1
    have k5 := div_le_div_of_nonneg_right hv (by norm_num : (0 : ℝ) ≤ 2 ^ 28)
    have k6 : ((v' : ℝ) + C.Rp * (2 * d0) / 2 ^ 28) / 2 ^ 28 = v' / 2 ^ 28 + 2 * d0 / 2 ^ 28 * ((C.Rp : ℝ) / 2 ^ 28) := by ring
    rw [mul_sub, add_div, add_mul] at k4
    linarith
  obtain ⟨r1, r2, r3⟩ := H.rrg hp
  have hrl : (C.rl : ℝ) / 2 ^ 28 ≤ C.rr p := by rw [H.rl]; exact r1
  have rl0 : (0 : ℝ) ≤ (C.rl : ℝ) / 2 ^ 28 := by positivity
  have rr0 : 0 ≤ C.rr p := rl0.trans hrl
  have v0 : (0 : ℝ) < (v' : ℝ) / 2 ^ 28 := div_pos (Nat.cast_pos.2 (by omega)) (by norm_num)
  obtain ⟨α, hα, hα0⟩ := Rule.root_near (g := fun α => sig * GG (C.rr p) α (ptL idx) η) (g' := fun α => sig * (2 * C.rr p * VV α (ptL idx) η)) (m := am)
    (γ := 2 * (C.rl / 2 ^ 28) * (v' / 2 ^ 28)) (δ := d / 2 ^ 28) (by positivity)
    (fun β _ => by
      have := (gg_deriv (C.rr p) (ptL idx).1 (√3 * (ptL idx).2) η.1 (√3 * η.2) β).const_mul sig
      rw [← VV_eq] at this
      simpa only [← GG_eq] using this)
    (fun β hβ => by
      have := hV β hβ
      have v1 := v0.le
      calc 2 * ((C.rl : ℝ) / 2 ^ 28) * (v' / 2 ^ 28) ≤ 2 * C.rr p * (sig * VV β (ptL idx) η) := by gcongr
        _ = _ := by ring)
    (by rw [abs_mul, sigA, one_mul]; exact hG1.trans htot)
  refine ⟨α, ?_, ?_, ?_, ?_⟩
  · obtain ⟨u1, u2⟩ := unit_mem
    rw [rad_posE]
    have er : rad ((d * 4096 + (t / 2 ^ 19 + 2) : ℕ) : ℝ) = 2 * Real.pi * 2 ^ 40 / TU * (((d : ℝ) * 4096 + (((t / 2 ^ 19 : ℕ) : ℝ) + 2)) / 2 ^ 40) := by
      rw [rad]; push_cast; ring
    rw [er]
    have q := shr_ge t 19
    rw [shr'] at q
    generalize ((t / 2 ^ 19 : ℕ) : ℝ) = q' at *
    generalize 2 * Real.pi * 2 ^ 40 / (TU : ℝ) = κ at *
    set th := (thPol h).ev x y (2 * p - 1) / 2 ^ 28
    have t0 : (0 : ℝ) ≤ t := by positivity
    have dd0 : (0 : ℝ) ≤ d := by positivity
    have hq : 0 ≤ ((d : ℝ) * 4096 + (q' + 2)) / 2 ^ 40 := by
      have : 0 ≤ (t : ℝ) / 2 ^ 19 := by positivity
      have : 0 ≤ (d : ℝ) * 4096 + (q' + 2) := by linarith
      positivity
    have k1 : |(κ - 1) * th| ≤ 1 / 2 ^ 32 * (t / 2 ^ 28) := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ κ - 1)]
      exact mul_le_mul (by linarith) hθt (abs_nonneg _) (by norm_num)
    have k2 := le_mul_of_one_le_left hq u1
    have k3 : (d : ℝ) / 2 ^ 28 + 1 / 2 ^ 32 * (t / 2 ^ 28) ≤ ((d : ℝ) * 4096 + (q' + 2)) / 2 ^ 40 := by
      norm_num at q ⊢; linarith
    have := abs_le.1 k1
    have e : α - (tang (h % 8192) + κ * th) = (α - am) - (κ - 1) * th := by rw [ham]; ring
    rw [e, abs_le]; constructor <;> linarith [hα.1, hα.2]
  · rcases mul_eq_zero.1 hα0 with h0 | h0
    · rw [h0] at sig2; norm_num at sig2
    · exact h0
  · intro h1; have := hV α hα; rw [hsig, if_pos h1, one_mul] at this; linarith
  · intro h1; have := hV α hα; rw [hsig, if_neg (by omega)] at this; linarith

/-- both coordinates of the center `l - η` in the turned frame -/
theorem Ctx.approx_UV (H : Ctx b C idx η x y Px Py Pq rc rho i j) {c s : ℤ} {α : ℝ} (hc : |c| ≤ 2 ^ 28) (hs : |s| ≤ 2 ^ 28)
    (hc' : |(c : ℝ) / 2 ^ 28 - Real.cos α| ≤ 1 / 2 ^ 28) (hs' : |(s : ℝ) / 2 ^ 28 - Real.sin α| ≤ 1 / 2 ^ 28) (z : ℝ) :
    |(Real.cos α * (2 * i + j - η.1) + Real.sin α * (√3 * j - √3 * η.2)) - (pU ((2 * i + j) * 2 ^ 28) (j * S3) c s Px Py).ev x y z / 2 ^ 56| ≤ ((b.eY : ℝ) + C.k0) / 2 ^ 28 ∧
    |(Real.cos α * (√3 * j - √3 * η.2) - Real.sin α * (2 * i + j - η.1)) - (pV ((2 * i + j) * 2 ^ 28) (j * S3) c s Px Py).ev x y z / 2 ^ 56| ≤ ((b.eY : ℝ) + C.k0) / 2 ^ 28 := by
  have hm := H.m_le
  have hc1 : |(c : ℝ) / 2 ^ 28| ≤ 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 28), div_le_one (by norm_num)]; exact_mod_cast hc
  have hs1 : |(s : ℝ) / 2 ^ 28| ≤ 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 28), div_le_one (by norm_num)]; exact_mod_cast hs
  have hB : |((j * S3 : ℤ) : ℝ) / 2 ^ 28 - Py.ev x y z / 2 ^ 28 - (√3 * j - Py.ev x y z / 2 ^ 28)| ≤ |(j : ℝ)| * (1 / 2 ^ 28) := by rw [sub_sub_sub_cancel_right]; exact J2
  have a1 := (geo_tabV (by positivity) (by norm_num) (H.lY z) hc' hs' hc1 hB).trans (mul_le_mul_of_nonneg_left hm (by norm_num))
  have b1 := (tabU (by positivity) (by norm_num) (H.lY z) hc' hs' hs1 hB).trans (mul_le_mul_of_nonneg_left hm (by norm_num))
  have a2 := cs2 (by norm_num) (by positivity) (show Real.cos α ^ 2 + (-Real.sin α) ^ 2 ≤ 1 ^ 2 by rw [neg_sq, Real.cos_sq_add_sin_sq]; norm_num) ((add_comm _ _).trans_le (H.ptY z))
  have b2 := cs2 (by norm_num) (by positivity) (show Real.cos α ^ 2 + Real.sin α ^ 2 ≤ 1 ^ 2 by rw [Real.cos_sq_add_sin_sq]; norm_num) (H.ptY z)
  have eV : (pV ((2 * i + j) * 2 ^ 28) (j * S3) c s Px Py).ev x y z / 2 ^ 56 = ((c : ℝ) / 2 ^ 28 * (((j * S3 : ℤ) : ℝ) / 2 ^ 28 - Py.ev x y z / 2 ^ 28) - s / 2 ^ 28 * (2 * i + j - Px.ev x y z / 2 ^ 28)) := by
    rw [pV_ev]; push_cast; ring
  have eU : (pU ((2 * i + j) * 2 ^ 28) (j * S3) c s Px Py).ev x y z / 2 ^ 56 = ((c : ℝ) / 2 ^ 28 * (2 * i + j - Px.ev x y z / 2 ^ 28) + s / 2 ^ 28 * (((j * S3 : ℤ) : ℝ) / 2 ^ 28 - Py.ev x y z / 2 ^ 28)) := by
    rw [pU_ev]; push_cast; ring
  obtain ⟨K, k1, k2⟩ := H.k0
  have hRp : (C.Rp : ℝ) / 2 ^ 28 = (rc + rho : ℝ) / 2 ^ 28 + 3.5 := by rw [H.Rp]; push_cast; norm_num [add_div]
  have k3 : 1 / 2 ^ 28 * (2 * ((rc + rho : ℝ) / 2 ^ 28 + 3.5)) ≤ (C.k0 : ℝ) / 2 ^ 28 := by
    rw [← hRp, one_div_mul_eq_div]
    have : (C.k0 : ℝ) = 8 * K * K + 4 * K * (K + 2) + 16 := by rw [k2]; push_cast; ring
    have : (0 : ℝ) ≤ K := by positivity
    gcongr; nlinarith
  rw [eU, eV, add_div]
  have := abs_le.1 a1; have := abs_le.1 a2; have := abs_le.1 b1; have := abs_le.1 b2
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- the common part of `outside` and `inside` -/
theorem Ctx.at_angle (H : Ctx b C idx η x y Px Py Pq rc rho i j) (ht : TabOK tab) (a : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∃ w gY v, 0 ≤ w ∧ |gY - v| ≤ (errA b C 0 : ℝ) / 2 ^ 28 + b.eY / 2 ^ 28 * (rho / 2 ^ 28) ∧ |GG (C.rr p) (tang a) (ptL idx) η - gY| ≤ 2 * (b.eY / 2 ^ 28 * w) ∧
      w ^ 2 ≤ gY + 2.44 * w ∧ w ^ 2 ≤ GG (C.rr p) (tang a) (ptL idx) η + 2.44 * w ∧
      ((rngC (gA tab b C idx a) : ℝ) - 5 * c0) - rngR (gA tab b C idx a) ≤ 2 * (v * 2 ^ 140) ∧ 2 * (v * 2 ^ 140) ≤ ((rngC (gA tab b C idx a) : ℝ) - 5 * c0) + rngR (gA tab b C idx a) ∧
      ∀ L, 0 ≤ L → (ptN idx : ℝ) ≤ L ^ 2 → w ≤ C.rr p + L := by
  have hx := H.hx; have hy := H.hy
  obtain ⟨c, s, t1, t2, hc, hs, hc', hs'⟩ := trig ht a
  have rG := gP0_rep (N := ptN idx) H.Yx H.Yy H.NYx H.NYy H.X H.J t1 t2 H.R H.R2
  have hn : (cst 0).n1 ≤ ((0 : ℕ) : ℤ) := by rw [n1_cst]; simp
  have nG := H.n1_G hc hs hn (by norm_num)
  obtain ⟨w, gY, w0, w1, w2, w3, w4, wl⟩ := H.near' hc hs hc' hs' (s2_cst 0) hn (by norm_num) hp rfl
  rw [ev_cst, Int.cast_zero, zero_div, add_zero] at w2 w4
  have r := rng_ev rG nG hx hy (two_sub_one hp)
  refine ⟨w, gY, _, w0, w1, w2, w3, w4, ?_⟩
  rw [← and_assoc]; refine ⟨?_, wl⟩
  rw [div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ^ 140 ≠ 0)]
  exact r
theorem Ctx.outside_ptG (H : Ctx b C idx η x y Px Py Pq rc rho i j) (ht : TabOK tab) {a : ℕ}
    (h : (fun z => (fun l => Nat.blt (errN b C (ptN idx) 0 l) l) ((rngC z -' rngR z -' 5 *' c0) >>' 113)) (gA tab b C idx a) = true)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) : 0 < GG (C.rr p) (tang a) (ptL idx) η := by
  obtain ⟨w, gY, v, w0, w1, w2, w3, w4, r1, -, wl⟩ := H.at_angle ht a hp
  beta_reduce at h
  generalize gA tab b C idx a = z at *
  obtain ⟨l, hl⟩ : ∃ l, l = (rngC z -' rngR z -' 5 *' c0) >>' 113 := ⟨_, rfl⟩
  have h1 : errN b C (ptN idx) 0 l < l := by
    have : Nat.blt (errN b C (ptN idx) 0 l) l = true := by rw [hl]; exact h
    exact Nat.blt_eq.mp this
  have h2 : (l : ℝ) * 2 ^ 113 ≤ ((rngC z : ℝ) - 5 * c0) - rngR z := by
    have q := shr_le (rngC z -' rngR z -' 5 *' c0) 113
    rw [← hl, le_div_iff₀ (by positivity)] at q
    have p0 : 0 < rngC z -' rngR z -' 5 *' c0 := by
      rcases Nat.eq_zero_or_pos (rngC z -' rngR z -' 5 *' c0) with h | h
      · rw [h, shr', Nat.zero_div] at hl; omega
      · exact h
    simp only [sub', mul'] at q p0
    generalize c0 = c at *
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at q
    push_cast at q; linarith
  have h3 : (l : ℝ) / 2 ^ 28 ≤ v := by
    have := h2.trans r1
    generalize (c0 : ℝ) = c at *
    norm_num at this ⊢; linarith
  have h4 : (errN b C (ptN idx) 0 l : ℝ) / 2 ^ 28 < l / 2 ^ 28 := div_lt_div_of_pos_right (Nat.cast_lt.2 h1) (by norm_num)
  have he := nonneg_e b
  have l1 : 0 ≤ (b.eY : ℝ) / 2 ^ 28 * ((l : ℝ) / 2 ^ 28 + errA b C 0 / 2 ^ 28) := by positivity
  by_contra hc
  rw [not_lt] at hc
  have := w_le' hc w4
  have l2 : (0 : ℝ) ≤ (l : ℝ) / 2 ^ 28 + errA b C 0 / 2 ^ 28 := by positivity
  have E := H.errN_ge (t := 0) (g := l) hp (by linarith) wl
  have a1 := abs_le.1 w1; have a2 := abs_le.1 w2
  linarith
theorem Ctx.outhex_pt (H : Ctx b C idx η x y Px Py Pq rc rho i j) (ht : TabOK tab) (hη : η ∈ Hex) {a : ℕ} (h : outhex tab b C idx a = true)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) : 0 < GG (C.rr p) (tang a) (ptL idx) η := by
  obtain ⟨c, s, t1, t2, hc, hs, hc', hs'⟩ := trig ht a
  have rU := gU_rep H.NYx H.NYy H.X H.J t1 t2
  have nU : (pU ((2 * i + j) * 2 ^ 28) (j * S3) c s Px Py).n1 < 2 ^ 157 := (pU_n1 (by norm_num) hc hs H.size.1).trans_lt (by norm_num)
  have g := (rng_ev rU nU H.hx H.hy (two_sub_one hp)).1
  have u := (abs_le.1 (H.approx_UV hc hs hc' hs' (2 * p - 1)).1).1
  unfold outhex at h; beta_reduce at h
  generalize bias (gU b (ptX idx) (ptJ idx) (cosR (entry tab a)) (sinR (entry tab a))) = z at *
  have h := Nat.blt_eq.mp h
  simp only [add', mul', shl'] at h
  have h : (5 * c0 + rngR z + (b.eY + C.k0 + 4) * 2 ^ 29 : ℝ) < rngC z + C.rl * 2 ^ 28 := by exact_mod_cast h
  obtain ⟨r1, -, r3⟩ := H.rrg hp
  rw [← H.rl] at r1 r3
  have f := Disks.center_far hη (ptI idx)
  have f : 0 ≤ nsq (η - ptL idx) - nsq η := sub_nonneg.2 f
  rw [H.l] at f
  simp only [nsq, Prod.fst_sub, Prod.snd_sub] at f
  generalize (pU ((2 * i + j) * 2 ^ 28) (j * S3) c s Px Py).ev x y (2 * p - 1) = v at *
  have e : GG (C.rr p) (tang a) (ptL idx) η = C.rr p * (C.rr p + 2 * (Real.cos (tang a) * (2 * i + j - η.1) + Real.sin (tang a) * (√3 * j - √3 * η.2))) +
      ((η.1 - (2 * i + j)) ^ 2 + 3 * (η.2 - j) ^ 2 - (η.1 ^ 2 + 3 * η.2 ^ 2)) := by
    rw [GG_eq, H.l]; simp only [gg]
    linear_combination ((j : ℝ) ^ 2 - 2 * j * η.2) * sq3
  rw [e]
  generalize Real.cos (tang a) * (2 * i + j - η.1) + Real.sin (tang a) * (√3 * j - √3 * η.2) = U at *
  have k : 0 < C.rr p + 2 * U := by
    have a1 : (C.rl : ℝ) / 2 ^ 28 + 2 * (v / 2 ^ 56) - 2 * ((b.eY + C.k0 : ℝ) / 2 ^ 28) > 0 := by
      generalize (c0 : ℝ) = q at *
      norm_num at h g ⊢; linarith
    linarith
  have := mul_pos (r3.trans_le r1) k
  linarith
theorem Ctx.outside_pt (H : Ctx b C idx η x y Px Py Pq rc rho i j) (ht : TabOK tab) (hη : η ∈ Hex) {a : ℕ} (h : outside tab b C idx a = true)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) : 0 < GG (C.rr p) (tang a) (ptL idx) η := by
  rcases (Bool.or_eq_true _ _).mp h with h | h
  · exact H.outside_ptG ht h hp
  · exact H.outhex_pt ht hη h hp
theorem Ctx.inside_pt (H : Ctx b C idx η x y Px Py Pq rc rho i j) (ht : TabOK tab) {a : ℕ} (h : inside tab b C idx a = true)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) : GG (C.rr p) (tang a) (ptL idx) η ≤ 0 := by
  obtain ⟨w, gY, v, w0, w1, w2, w3, w4, -, r1, wl⟩ := H.at_angle ht a hp
  unfold inside at h
  generalize gA tab b C idx a = z at *
  obtain ⟨l, hl⟩ : ∃ l, l = (5 *' c0 -' (rngC z +' rngR z)) >>' 113 := ⟨_, rfl⟩
  have h1 : errN b C (ptN idx) 0 0 < l := by
    have : Nat.blt (errN b C (ptN idx) 0 0) l = true := by rw [hl]; exact h
    exact Nat.blt_eq.mp this
  have h2 : ((rngC z : ℝ) - 5 * c0) + rngR z ≤ -((l : ℝ) * 2 ^ 113) := by
    have q := shr_le (5 *' c0 -' (rngC z +' rngR z)) 113
    rw [← hl, le_div_iff₀ (by positivity)] at q
    have p0 : 0 < 5 *' c0 -' (rngC z +' rngR z) := by
      rcases Nat.eq_zero_or_pos (5 *' c0 -' (rngC z +' rngR z)) with h | h
      · rw [h, shr', Nat.zero_div] at hl; omega
      · exact h
    simp only [sub', mul', add'] at q p0
    generalize c0 = c at *
    rw [Nat.cast_sub (by omega)] at q
    push_cast at q; linarith
  have h3 : v ≤ -((l : ℝ) / 2 ^ 28) := by
    have := r1.trans h2
    norm_num at this ⊢; linarith
  have h4 : (errN b C (ptN idx) 0 0 : ℝ) / 2 ^ 28 < l / 2 ^ 28 := div_lt_div_of_pos_right (Nat.cast_lt.2 h1) (by norm_num)
  have he := nonneg_e b
  have l1 : 0 ≤ (b.eY : ℝ) / 2 ^ 28 * ((errA b C 0 : ℝ) / 2 ^ 28) := by positivity
  have a1 := abs_le.1 w1; have a2 := abs_le.1 w2
  have r16 : (b.eY : ℝ) / 2 ^ 28 * (rho / 2 ^ 28) ≤ b.eY / 2 ^ 28 := by
    refine mul_le_of_le_one_right he ?_
    have : (rho : ℝ) ≤ 2 ^ 27 := by exact_mod_cast H.rho2
    rw [div_le_iff₀ (by norm_num)]; linarith
  have E0 : (0 : ℝ) ≤ (errA b C 0 : ℝ) / 2 ^ 28 := by positivity
  have old := errG_ge b C 0 0
  have ge : errA b C 0 / 2 ^ 28 + b.eY / 2 ^ 28 * (rho / 2 ^ 28) ≤ (errN b C (ptN idx) 0 0 : ℝ) / 2 ^ 28 := by
    have := H.errN_ge (t := 0) (g := 0) (w := 0) hp (by rw [Nat.cast_zero, zero_div]; linarith) (fun L hL _ => by have := H.rrg hp; linarith)
    rwa [mul_zero, mul_zero, add_zero] at this
  have := w_le' (S := gY) (by linarith) w3
  have E := H.errN_ge (t := 0) (g := 0) hp (by rw [Nat.cast_zero, zero_div]; linarith) wl
  linarith
theorem Ctx.side_pt (H : Ctx b C idx η x y Px Py Pq rc rho i j) (ht : TabOK tab) {sg a : ℕ} (hsg : sg ≤ 1) (h : sideOK tab b C idx sg a = true) : (sg = 1 → 0 < VV (tang a) (ptL idx) η) ∧ (sg = 0 → VV (tang a) (ptL idx) η < 0) := by
  have hx := H.hx; have hy := H.hy
  obtain ⟨c, s, t1, t2, hc, hs, hc', hs'⟩ := trig ht a
  have h1 := Nat.le_of_ble_eq_true h
  have S := H.slope_ge hc hs hc' hs' hsg (gV_rep H.NYx H.NYy H.X H.J t1 t2) h1
  rw [Nat.cast_zero, zero_div, mul_zero, add_zero] at S
  have := (div_pos (Nat.cast_pos (α := ℝ).2 h1) (by norm_num : (0 : ℝ) < 2 ^ 28)).trans_le S
  constructor
  · intro e; rw [if_pos e, one_mul] at this; exact this
  · intro e; rw [if_neg (by omega)] at this; linarith
end SigmaFifteen.Num
