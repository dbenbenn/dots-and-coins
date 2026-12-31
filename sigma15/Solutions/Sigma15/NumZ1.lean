import Solutions.Sigma15.NumZ0
import Solutions.Sigma15.NumGeoT
/-!
# The integer checker, first cell of distances: the ends of the arc of the origin
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open MeasureTheory SigmaFourteen Pol Arcs

theorem C1_OK : C1.OK := ⟨268435456, 1, le_rfl, by norm_num, by norm_num, by norm_num, rfl⟩
theorem C1_ann : annIn C1 8256 = true := by decide +kernel
theorem C1_rp : C1.rp = 268435457 := rfl
theorem C1_rho : C1.rho = 1 := rfl
theorem ptL_origin : ptL 8256 = 0 := by simp [ptL, ptI, latPt]
theorem mkCell_R (rc rho : ℕ) : Rq (mkCell rc rho).R (pR rc rho) := by
  have e : ((rc + rho * 2 ^ 1600 : ℕ) : ℤ) = (pR rc rho).enc := by
    rw [enc_eq, pR, encT, show 2 ^ 1600 = (2 ^ 160) ^ 10 by rw [← pow_mul]]; push_cast; ring
  have e' : (mkCell rc rho).R = rc + rho * 2 ^ 1600 := by
    have : (mkCell rc rho).R = rc +' rho <<' 1600 := by simp only [mkCell]
    rw [this, add', shl']
  rw [e']; unfold Rq; rw [e]
/-- `devK` for the slope `2 v` -/
theorem devK_one {Rp tot v e : ℕ} (h : 1 ≤ devK 268435456 Rp tot v e) : ∃ d d0 v' : ℕ, devK 268435456 Rp tot v e = d * 4096 + e ∧ d ≤ 2 * d0 ∧ 1 ≤ v' ∧
    (v' : ℝ) + Rp * (2 * d0) / 2 ^ 28 ≤ v ∧ (tot : ℝ) / 2 ^ 28 ≤ 2 * (v' / 2 ^ 28) * (d / 2 ^ 28) := by
  obtain ⟨d, d0, v', h1, h2, h3, h4, h5⟩ := devK_spec h
  exact ⟨d, d0, v', h1, h2, by omega, h4, by norm_num at h5 ⊢; linarith⟩

/-- the function that is tested: `r - 2 y e(α)` -/
theorem GG_one (α : ℝ) (y : PQ) : GG 1 α (ptL 8256) y = 1 - 2 * (Real.cos α * y.1 + √3 * Real.sin α * y.2) := by
  rw [GG_eq, ptL_origin]; unfold gg; simp only [Prod.fst_zero, Prod.snd_zero]; linear_combination (y.1 ^ 2 * 0 : ℝ) * Real.cos_sq_add_sin_sq α

attribute [local irreducible] C1 in
theorem endK0_sound {tab : ℕ} {b : Box} {C : Cell} {S : Set (PQ × ℝ × ℝ)} (ht : TabOK tab) (hb : b.OKS S) (hC : C.OK0) (h1 : C.rp ≤ 2 ^ 24) {sg h : ℕ} (hsg : sg ≤ 1)
    (hk : 1 ≤ endK0 tab b C sg h) {η : PQ} {x y p : ℝ} (hS : (η, x, y) ∈ S) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∃ α, |α - rad (posE h x y p)| ≤ rad (endK0 tab b C sg h) ∧ C.rr p + (GG 1 α (ptL 8256) η - 1) = 0 ∧
      (sg = 1 → 0 < VV α (ptL 8256) η) ∧ (sg = 0 → VV α (ptL 8256) η < 0) := by
  have hr := hC.rr_mem hp
  have hr1 : C.rr p ≤ 1 := hr.2.trans (by unfold Cell.r1; rw [div_le_one (by norm_num)]; exact_mod_cast h1.trans (by norm_num))
  obtain ⟨Px, Py, Pq, rc, rho, i, j, HH⟩ := ctx (idx := 8256) hb.pol hb.small (fun η x y h => ⟨(hb.pts η x y h).1, (hb.pts η x y h).2.1, (hb.pts η x y h).2.2.2.1.le⟩) C1_OK (by norm_num) C1_ann
  have H := HH η x y hS
  have hη := (hb.pts η x y hS).2.2.2.1
  clear HH
  have e1 : rc = 268435456 ∧ rho = 1 := by
    have h1 := H.rp; have h2 := H.crho
    have a1 := C1_rp
    have a2 := C1_rho
    omega
  have hx := H.hx; have hy := H.hy
  obtain ⟨c, s, t1, t2, hc, hs, hc', hs'⟩ := trig ht (h % 8192)
  have rG := gP_rep (N := ptN 8256) H.Yx H.Yy H.NYx H.NYy H.X H.J t1 t2 H.R H.R2 (thP_rep h)
  have rV := gV_rep H.NYx H.NYy H.X H.J t1 t2
  have hn : (thPol h).n1 ≤ thT h := (thPol_n1 h).le
  obtain ⟨rc', rho', c1, c2, c3, hCe⟩ := hC.is
  obtain ⟨P, hP⟩ : ∃ P, P = pG rc rho (pT ((2 * i + j) * 2 ^ 28) (j * S3) (ptN 8256) rc rho Px Py) (thPol h) (pU ((2 * i + j) * 2 ^ 28) (j * S3) c s Px Py) (pV ((2 * i + j) * 2 ^ 28) (j * S3) c s Px Py) := ⟨_, rfl⟩
  rw [← hP] at rG
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (P.add ((pR rc' rho').smul (2 ^ 112))).add (-cst ((1 <<' 140 : ℕ) : ℤ)) := ⟨_, rfl⟩
  have rQ : Rq (gP1 b C (cosR (entry tab (h % 8192))) (sinR (entry tab (h % 8192))) (thP h)) Q := by
    rw [hQ]; unfold gP1
    refine ((rG.add ((hCe ▸ mkCell_R rc' rho').shl 112)).add (Rep.neg ⟨?_, Rq.cst _⟩)).mod.q
    exact lt_PM (by rw [shl', one_mul]; exact Nat.pow_lt_pow_right (by norm_num) (by norm_num))
  have nQ : Q.n1 < 2 ^ 157 := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H.size
    have M0 : (0 : ℤ) ≤ 2 ^ 28 := by norm_num
    have hR : |(rc : ℤ)| + |(rho : ℤ)| ≤ 2 ^ 29 := by rw [Nat.abs_cast, Nat.abs_cast, e1.1, e1.2]; norm_num
    have hR' : |(rc' : ℤ)| + |(rho' : ℤ)| ≤ 60 * 2 ^ 28 := by rw [Nat.abs_cast, Nat.abs_cast]; exact_mod_cast c3
    have ht' : (thT h : ℤ) ≤ 2 ^ 29 := by exact_mod_cast thT_le h
    have b1 : P.n1 ≤ _ := hP ▸ pG_n1 (hn.trans ht') (pU_n1 M0 hc hs h1) (pV_n1 M0 hc hs h1) (pT_n1 hR h2 h3 h4 h5) hR
    rw [Nat.abs_cast] at b1
    have b2 : (2 : ℤ) ^ 140 * (ptN 8256 : ℤ) ≤ 2 ^ 140 * 3884 := mul_le_mul_of_nonneg_left h6 (by norm_num)
    have b3 : ((pR rc' rho').smul (2 ^ 112)).n1 ≤ 2 ^ 112 * (60 * 2 ^ 28) := by
      rw [n1_smul, n1, pR_s1, pR_s2, add_zero, abs_of_pos (by norm_num : (0 : ℤ) < 2 ^ 112)]; exact mul_le_mul_of_nonneg_left hR' (by norm_num)
    have b4 : (-cst ((1 <<' 140 : ℕ) : ℤ)).n1 = 2 ^ 140 := by rw [n1_neg, n1_cst, shl', one_mul]; norm_num
    have b5 := n1_add P ((pR rc' rho').smul (2 ^ 112)); have b6 := n1_add (P.add ((pR rc' rho').smul (2 ^ 112))) (-cst ((1 <<' 140 : ℕ) : ℤ))
    rw [← hQ, b4] at b6
    clear * - b1 b2 b3 b5 b6
    generalize (ptN 8256 : ℤ) = N at *
    generalize (P.add ((pR rc' rho').smul (2 ^ 112))).n1 = B at *
    generalize ((pR rc' rho').smul (2 ^ 112)).n1 = A at *
    norm_num at b1 b2 b3 b6 ⊢; linarith
  have ab := absG_ge rQ nQ hx hy (two_sub_one hp)
  obtain ⟨w, gY, w0, w1, w2, w3, -⟩ := H.near hc hs hc' hs' (thPol_s2 h) hn (thT_le h) hp rfl
  rw [← hP] at w1
  have eQ : Q.ev x y (2 * p - 1) / 2 ^ 140 = P.ev x y (2 * p - 1) / 2 ^ 140 + C.rr p - 1 := by
    have er : C.rr p = ((rc' : ℝ) + rho' * (2 * p - 1)) / 2 ^ 28 := by
      have a1 : ((mkCell rc' rho').rl : ℝ) = rc' - rho' := by simp only [mkCell, sub']; rw [Nat.cast_sub c2]
      have a2 : ((mkCell rc' rho').rp : ℝ) = rc' + rho' := by simp only [mkCell, add']; push_cast; rfl
      rw [hCe]; unfold Cell.rr Cell.r0 Cell.r1; rw [a1, a2]; ring
    rw [er, hQ, ev_add, ev_add, ev_smul, pR_ev, ev_neg, ev_cst, shl', one_mul]
    generalize P.ev x y (2 * p - 1) = v
    push_cast; norm_num; ring
  rw [eQ] at ab
  have e0 : endK0 tab b C sg h =
      devK 268435456 C1.Rp (absG (bias (gP1 b C (cosR (entry tab (h % 8192))) (sinR (entry tab (h % 8192))) (thP h))) +
        errG b C1 (thT h) (absG (bias (gP1 b C (cosR (entry tab (h % 8192))) (sinR (entry tab (h % 8192))) (thP h))) + 268435456) + 5)
        (slope b C1 sg (thT h) (bias (gV b (ptX 8256) (ptJ 8256) (cosR (entry tab (h % 8192))) (sinR (entry tab (h % 8192)))))) (thT h / 2 ^ 19 + 2) := by
    simp only [endK0, shr', add', mod']
  generalize absG (bias (gP1 b C (cosR (entry tab (h % 8192))) (sinR (entry tab (h % 8192))) (thP h))) = g at *
  generalize P.ev x y (2 * p - 1) / 2 ^ 140 = v at *
  rw [e0] at hk ⊢
  obtain ⟨d, d0, v', hd, hd2, hv4, hv, htot⟩ := devK_one hk
  rw [hd]
  have sl1 : 1 ≤ slope b C1 sg (thT h) (bias (gV b (ptX 8256) (ptJ 8256) (cosR (entry tab (h % 8192))) (sinR (entry tab (h % 8192))))) := by
    have : (0 : ℝ) ≤ C1.Rp * (2 * d0) / 2 ^ 28 := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (by norm_num)
    have : v' ≤ slope b C1 sg (thT h) (bias (gV b (ptX 8256) (ptJ 8256) (cosR (entry tab (h % 8192))) (sinR (entry tab (h % 8192))))) := by
      refine Nat.cast_le (α := ℝ).1 ?_
      linarith
    omega
  have Sl := H.slope_ge hc hs hc' hs' hsg rV sl1
  generalize slope b C1 sg (thT h) (bias (gV b (ptX 8256) (ptJ 8256) (cosR (entry tab (h % 8192))) (sinR (entry tab (h % 8192))))) = sl at *
  have a3 : (|(thPol h).b| + (thPol h).s1 + (thPol h).s2 : ℤ) ≤ ((thT h : ℤ) : ℝ) := Int.cast_le.2 hn
  generalize thT h = t at *
  set sig : ℝ := if sg = 1 then 1 else -1 with hsig
  have sig2 : sig * sig = 1 := by rw [hsig]; split_ifs <;> norm_num
  have sigA : |sig| = 1 := by rw [hsig]; split_ifs <;> norm_num
  set am := tang (h % 8192) + (thPol h).ev x y (2 * p - 1) / 2 ^ 28 with ham
  have he := nonneg_e b; have he1 := H.e16
  have rr1 : |C1.rr p - 1| ≤ 1 / 2 ^ 28 := by
    rw [H.rr, e1.1, e1.2, show (((268435456 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * (2 * p - 1)) / 2 ^ 28 - 1 = (2 * p - 1) / 2 ^ 28 by push_cast; ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 28)]
    exact div_le_div_of_nonneg_right (two_sub_one hp) (by norm_num)
  -- from the distance `C1.rr p` to `1`
  have hone : |GG (C1.rr p) am (ptL 8256) η - GG 1 am (ptL 8256) η| ≤ 5 / 2 ^ 28 := by
    generalize am = a
    have u := cs2 (by norm_num) (by norm_num) (show Real.cos a ^ 2 + Real.sin a ^ 2 ≤ 1 ^ 2 by rw [Real.cos_sq_add_sin_sq]; norm_num) H.nq
    have e : GG (C1.rr p) a (ptL 8256) η - GG 1 a (ptL 8256) η = (C1.rr p - 1) * (C1.rr p + 1 - 2 * (Real.cos a * η.1 + Real.sin a * (√3 * η.2))) := by
      rw [GG_eq, GG_eq, ptL_origin]; unfold gg; simp only [Prod.fst_zero, Prod.snd_zero]; ring
    have r2 : |C1.rr p + 1 - 2 * (Real.cos a * η.1 + Real.sin a * (√3 * η.2))| ≤ 5 := by
      have a1 := abs_le.1 rr1; have a2 := abs_le.1 u
      norm_num at a1 a2
      rw [abs_le]; constructor <;> linarith
    rw [e, abs_mul]
    calc _ ≤ 1 / 2 ^ 28 * 5 := mul_le_mul rr1 r2 (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have hG1 : |C.rr p + (GG 1 am (ptL 8256) η - 1)| ≤ ((g + errG b C1 t (g + 268435456) + 5 : ℕ) : ℝ) / 2 ^ 28 := by
    have E := errG_ge b C1 t (g + 268435456)
    have a1 := abs_le.1 ab; have a2 := abs_le.1 w1
    have g0 : (0 : ℝ) ≤ (g : ℝ) / 2 ^ 28 := by positivity
    have gg : ((g + 268435456 : ℕ) : ℝ) / 2 ^ 28 = g / 2 ^ 28 + 1 := by push_cast; norm_num [add_div]
    rw [gg] at E
    have E0 : (0 : ℝ) ≤ (errA b C1 t : ℝ) / 2 ^ 28 := by positivity
    have := w_le (w := w) (S := ((g : ℝ) / 2 ^ 28 + 1) + errA b C1 t / 2 ^ 28) (by positivity) (by linarith [hr.1])
    have := mul_le_mul_of_nonneg_left this he
    have a3 := abs_le.1 w2
    have a4 := abs_le.1 hone
    rw [Nat.cast_add, Nat.cast_add, add_div, add_div, Nat.cast_ofNat, abs_le]; constructor <;> linarith
  have hθt : |(thPol h).ev x y (2 * p - 1) / 2 ^ 28| ≤ (t : ℝ) / 2 ^ 28 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 28)]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    have a1 := lin_le hx hy (two_sub_one hp) (thPol h); have a2 := quad_le hx hy (two_sub_one hp) (thPol h)
    rw [ev_eq]; push_cast at a3
    exact (abs_add_three _ _ _).trans (by linarith)
  have hd2' : (d : ℝ) ≤ 2 * d0 := by exact_mod_cast hd2
  have Rp0 : (0 : ℝ) ≤ (C1.Rp : ℝ) / 2 ^ 28 := div_nonneg (Nat.cast_nonneg _) (by norm_num)
  have hRp : (C1.Rp : ℝ) / 2 ^ 28 = (rc + rho : ℝ) / 2 ^ 28 + 3.5 := by rw [H.Rp]; push_cast; norm_num [add_div]
  have hly : ((ptL 8256).1 - η.1) ^ 2 + (√3 * (ptL 8256).2 - √3 * η.2) ^ 2 ≤ ((C1.Rp : ℝ) / 2 ^ 28) ^ 2 := by
    rw [H.l]; refine (H.ly).trans ?_
    rw [hRp]; gcongr; norm_num
  have hV : ∀ β ∈ Set.Icc (am - d / 2 ^ 28) (am + d / 2 ^ 28), (v' : ℝ) / 2 ^ 28 ≤ sig * VV β (ptL 8256) η := by
    intro β hβ
    have k1 : |β - tang (h % 8192)| ≤ (2 * d0 + t) / 2 ^ 28 := by
      have := abs_le.1 hθt
      have : (d : ℝ) / 2 ^ 28 ≤ 2 * d0 / 2 ^ 28 := by gcongr
      rw [add_div, abs_le]; constructor <;> linarith [hβ.1, hβ.2]
    have k2 := (VV_lip Rp0 hly β (tang (h % 8192))).trans (mul_le_mul_of_nonneg_right k1 Rp0)
    have k3 : |sig * (VV β (ptL 8256) η - VV (tang (h % 8192)) (ptL 8256) η)| ≤ (2 * d0 + t) / 2 ^ 28 * ((C1.Rp : ℝ) / 2 ^ 28) := by rw [abs_mul, sigA, one_mul]; exact k2
    have k4 := (abs_le.1 k3).1
    have k5 := div_le_div_of_nonneg_right hv (by norm_num : (0 : ℝ) ≤ 2 ^ 28)
    have k6 : ((v' : ℝ) + C1.Rp * (2 * d0) / 2 ^ 28) / 2 ^ 28 = v' / 2 ^ 28 + 2 * d0 / 2 ^ 28 * ((C1.Rp : ℝ) / 2 ^ 28) := by ring
    rw [mul_sub, add_div, add_mul] at k4
    linarith
  have v0 : (0 : ℝ) < (v' : ℝ) / 2 ^ 28 := div_pos (Nat.cast_pos.2 (by omega)) (by norm_num)
  obtain ⟨α, hα, hα0⟩ := Rule.root_near (g := fun α => sig * (C.rr p + (GG 1 α (ptL 8256) η - 1))) (g' := fun α => sig * (2 * 1 * VV α (ptL 8256) η)) (m := am)
    (γ := 2 * (v' / 2 ^ 28)) (δ := d / 2 ^ 28) (by positivity)
    (fun β _ => by
      have := (((gg_deriv 1 (ptL 8256).1 (√3 * (ptL 8256).2) η.1 (√3 * η.2) β).sub_const 1).const_add (C.rr p)).const_mul sig
      rw [← VV_eq] at this
      simpa only [← GG_eq] using this)
    (fun β hβ => by have := hV β hβ; linarith)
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
end SigmaFifteen.Num
