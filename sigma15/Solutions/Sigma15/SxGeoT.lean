import Solutions.Sigma15.SxGeo6
/-!
# Up to 16384 tiles: a regular end at one point
Copy of `NumGeoT.lean` for the unit and the accumulators of `SxDef.lean`, made by `native/pairs/clone`.
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.NF
open SigmaFifteen.Num hiding sq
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
        (slope b C sg (thT h) (bias (gV b (ptX idx) (ptJ idx) (cosR (entry tab (h % 8192))) (sinR (entry tab (h % 8192)))))) (thT h / 2 ^ 18 + 2) := by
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
    have er : rad ((d * 4096 + (t / 2 ^ 18 + 2) : ℕ) : ℝ) = 2 * Real.pi * 2 ^ 40 / TU * (((d : ℝ) * 4096 + (((t / 2 ^ 18 : ℕ) : ℝ) + 2)) / 2 ^ 40) := by
      rw [rad]; push_cast; ring
    rw [er]
    have q := shr_ge t 18
    rw [shr'] at q
    generalize ((t / 2 ^ 18 : ℕ) : ℝ) = q' at *
    generalize 2 * Real.pi * 2 ^ 40 / (TU : ℝ) = κ at *
    set th := (thPol h).ev x y (2 * p - 1) / 2 ^ 28
    have t0 : (0 : ℝ) ≤ t := by positivity
    have dd0 : (0 : ℝ) ≤ d := by positivity
    have hq : 0 ≤ ((d : ℝ) * 4096 + (q' + 2)) / 2 ^ 40 := by
      have : 0 ≤ (t : ℝ) / 2 ^ 18 := by positivity
      have : 0 ≤ (d : ℝ) * 4096 + (q' + 2) := by linarith
      positivity
    have k1 : |(κ - 1) * th| ≤ 1 / 2 ^ 30 * (t / 2 ^ 28) := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ κ - 1)]
      exact mul_le_mul (by linarith) hθt (abs_nonneg _) (by norm_num)
    have k2 := le_mul_of_one_le_left hq u1
    have k3 : (d : ℝ) / 2 ^ 28 + 1 / 2 ^ 30 * (t / 2 ^ 28) ≤ ((d : ℝ) * 4096 + (q' + 2)) / 2 ^ 40 := by
      norm_num at q ⊢; linarith
    have := abs_le.1 k1
    have e : α - (tang (h % 8192) + κ * th) = (α - am) - (κ - 1) * th := by rw [ham]; ring
    rw [e, abs_le]; constructor <;> linarith [hα.1, hα.2]
  · rcases mul_eq_zero.1 hα0 with h0 | h0
    · rw [h0] at sig2; norm_num at sig2
    · exact h0
  · intro h1; have := hV α hα; rw [hsig, if_pos h1, one_mul] at this; linarith
  · intro h1; have := hV α hα; rw [hsig, if_neg (by omega)] at this; linarith

end SigmaFifteen.NF
