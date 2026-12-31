import Solutions.Sigma15.SxB3
import Solutions.Sigma15.SxB4
/-!
# Tests with machine integers: a regular end
`end_core` is the proof of `NF.Ctx.endK_pt` from a bound `g` of the exact polynomial `G` and a lower bound `sl` of the slope.
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.NF
open SigmaFifteen.Num hiding sq
open MeasureTheory SigmaFourteen Pol Arcs

theorem end_core {b : Box} {C : Cell} {idx : ℕ} {η : PQ} {x y : ℝ} {Px Py Pq : Pol} {rc rho : ℕ} {i j : ℤ} (H : Ctx b C idx η x y Px Py Pq rc rho i j) {sg h : ℕ}
    {c s : ℤ} (hc : |c| ≤ 2 ^ 28) (hs : |s| ≤ 2 ^ 28) (hc' : |(c : ℝ) / 2 ^ 28 - Real.cos (tang (h % 8192))| ≤ 1 / 2 ^ 28) (hs' : |(s : ℝ) / 2 ^ 28 - Real.sin (tang (h % 8192))| ≤ 1 / 2 ^ 28)
    {g sl : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (ab : |(pG rc rho (pT ((2 * i + j) * 2 ^ 28) (j * S3) (ptN idx) rc rho Px Py) (thPol h) (pU ((2 * i + j) * 2 ^ 28) (j * S3) c s Px Py)
      (pV ((2 * i + j) * 2 ^ 28) (j * S3) c s Px Py)).ev x y (2 * p - 1) / 2 ^ 140| ≤ (g : ℝ) / 2 ^ 28)
    (S : 1 ≤ sl → (sl : ℝ) / 2 ^ 28 + C.Rp / 2 ^ 28 * ((thT h : ℕ) / 2 ^ 28) ≤ (if sg = 1 then 1 else -1) * VV (tang (h % 8192)) (ptL idx) η)
    (hk : 1 ≤ devK C.rl C.Rp (g + errN b C (ptN idx) (thT h) g) sl (thT h / 2 ^ 18 + 2)) :
    ∃ α, |α - rad (posE h x y p)| ≤ rad (devK C.rl C.Rp (g + errN b C (ptN idx) (thT h) g) sl (thT h / 2 ^ 18 + 2)) ∧ GG (C.rr p) α (ptL idx) η = 0 ∧
      (sg = 1 → 0 < VV α (ptL idx) η) ∧ (sg ≠ 1 → VV α (ptL idx) η < 0) := by
  have hx := H.hx; have hy := H.hy
  have hn : (thPol h).n1 ≤ thT h := (thPol_n1 h).le
  obtain ⟨w, gY, w0, w1, w2, w3, -, wl⟩ := H.near' hc hs hc' hs' (thPol_s2 h) hn (thT_le h) hp rfl
  generalize (pG rc rho (pT ((2 * i + j) * 2 ^ 28) (j * S3) (ptN idx) rc rho Px Py) (thPol h) (pU ((2 * i + j) * 2 ^ 28) (j * S3) c s Px Py) (pV ((2 * i + j) * 2 ^ 28) (j * S3) c s Px Py)).ev x y (2 * p - 1) / 2 ^ 140 = v at *
  obtain ⟨d, d0, v', hd, hd2, hv4, hv, htot⟩ := devK_spec hk
  rw [hd]
  have sl1 : 1 ≤ sl := by
    have : (0 : ℝ) ≤ C.Rp * (2 * d0) / 2 ^ 28 := by positivity
    have : v' ≤ sl := by
      refine Nat.cast_le (α := ℝ).1 ?_
      linarith
    omega
  have S := S sl1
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
namespace SigmaFifteen.Sx
open SigmaFifteen.Num SigmaFifteen.Num.Pol SigmaFourteen Arcs

theorem thT_eq {t : L4 BT} {h : ℕ} (e : t.pol = thPol h) : thT t = Num.thT h := by
  have k : ((thT t : ℕ) : ℤ) = t.pol.n1 := by
    unfold thT; push_cast
    rw [abs_cast _ (by decide), abs_cast _ (by decide), abs_cast _ (by decide), abs_cast _ (by decide)]
    simp only [n1, s1, s2, L4.pol]; norm_num; ring
  rw [e, thPol_n1] at k; exact_mod_cast k

/-- **The slope** -/
theorem slope_ge' {b : Box} {C : Cell} {idx : ℕ} {η : PQ} {x y : ℝ} {Px Py Pq : Pol} {rc rho : ℕ} {i j : ℤ} (H : Ctx b C idx η x y Px Py Pq rc rho i j)
    {c s : ℤ} {α : ℝ} (hc : |c| ≤ 2 ^ 28) (hs : |s| ≤ 2 ^ 28) (hc' : |(c : ℝ) / 2 ^ 28 - Real.cos α| ≤ 1 / 2 ^ 28) (hs' : |(s : ℝ) / 2 ^ 28 - Real.sin α| ≤ 1 / 2 ^ 28)
    {a : I BU} (h : |2 ^ 16 * a.v - (pV ((2 * i + j) * 2 ^ 28) (j * S3) c s Px Py).b| ≤ 2 * 2 ^ 16) {sg : Bool} (hsg : ¬(if sg then a.x ≤ 0 else 0 ≤ a.x)) {t sl : ℕ}
    (hsl : sl = a.abs >>> 12 - (b.a1 + b.a2 + b.eY + (C.Rp * t) >>> 28 + C.k0 + 1)) (h1 : 1 ≤ sl) :
    (sl : ℝ) / 2 ^ 28 + C.Rp / 2 ^ 28 * (t / 2 ^ 28) ≤ (if sg.toNat = 1 then 1 else -1) * VV α (ptL idx) η := by
  have A := abs_le.1 (H.approx_V hc hs hc' hs')
  generalize (pV ((2 * i + j) * 2 ^ 28) (j * S3) c s Px Py).b = V at *
  have h := abs_le.1 h
  have h2 : (-(2 * 2 ^ 16) : ℝ) ≤ 2 ^ 16 * a.v - V := by exact_mod_cast h.1
  have h3 : (2 ^ 16 * a.v - V : ℝ) ≤ 2 * 2 ^ 16 := by exact_mod_cast h.2
  have q1 := shr_le a.abs 12
  have q2 := shr_ge (C.Rp * t) 28
  have e1 : (sl : ℝ) = ((a.abs >>' 12 : ℕ) : ℝ) - (b.a1 + b.a2 + b.eY + (((C.Rp * t) >>' 28 : ℕ) : ℝ) + C.k0 + 1) := by
    have e : sl = a.abs >>' 12 - (b.a1 + b.a2 + b.eY + (C.Rp * t) >>' 28 + C.k0 + 1) := hsl
    rw [e] at h1 ⊢; rw [Nat.cast_sub (by omega)]; push_cast; rfl
  have e2 : (a.abs : ℝ) = (if sg.toNat = 1 then 1 else -1) * a.v := by
    have e : (a.abs : ℤ) = |a.v| := abs_cast a (by decide)
    have e' : (a.abs : ℝ) = |(a.v : ℝ)| := by exact_mod_cast e
    rw [e']
    cases sg
    · have hsg : ¬ (0 : ℤ) ≤ a.v := fun k => hsg (by rw [if_neg (by decide)]; exact Int64.le_iff_toInt_le.2 k)
      rw [if_neg (by decide), abs_of_neg (by exact_mod_cast not_le.1 hsg)]; ring
    · have hsg : ¬ a.v ≤ (0 : ℤ) := fun k => hsg (by rw [if_pos rfl]; exact Int64.le_iff_toInt_le.2 k)
      rw [if_pos (by decide), abs_of_pos (by exact_mod_cast not_le.1 hsg)]; ring
  have q3 : (a.abs : ℝ) / 2 ^ 40 - 2 / 2 ^ 40 - ((b.a1 : ℝ) + b.a2 + b.eY + C.k0 - 2) / 2 ^ 28 ≤ (if sg.toNat = 1 then 1 else -1) * VV α (ptL idx) η := by
    rw [e2]; split_ifs <;> norm_num at A h2 h3 ⊢ <;> linarith
  refine le_trans ?_ q3
  rw [e1]
  push_cast at q2
  norm_num at q1 q2 ⊢
  linarith

theorem two_scales {u v g : ℝ} (G : |2 ^ 100 * u - v| ≤ 8192 * 2 ^ 100) (h : (|u| + 8192) / 2 ^ 40 ≤ g) : |v / 2 ^ 140| ≤ g := by
  refine le_trans ?_ h
  have G := abs_le.1 G; have u1 := le_abs_self u; have u2 := neg_abs_le u
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 140), div_le_div_iff₀ (by norm_num) (by norm_num)]
  have : |v| ≤ 2 ^ 100 * (|u| + 8192) := by rw [abs_le]; constructor <;> linarith
  norm_num at this ⊢; linarith

/-- **A regular end** -/
theorem specEnd : SpecEnd := by
  intro tab b B C c S idx D htab hb hB hC hc hi ha hD a h t sg co si k _ hh h1 h2 hk hk1 η x y hη p hp
  obtain ⟨Px, Py, Pq, rc, rho, i, j, H⟩ := ctxS hb hC hi ha
  have H := H η x y hη
  have hx := H.hx; have hy := H.hy; have hz := two_sub_one hp
  obtain ⟨b0, b1, b2, b3⟩ := Bx_of H.Yx H.Yy H.Q H.bdx H.bdy H.bdq hB
  obtain ⟨c0, cv⟩ := Ce_of H.hC H.rc1 hc
  obtain ⟨d1, d2, d3, d4⟩ := Dk_of H.l hD
  obtain ⟨t1, t2, t3, t4⟩ := trig' htab h1 h2
  rw [← hh.ha] at t3 t4
  have et : t.pol = thPol h := by simp only [L4.pol, thPol, hh.t0, hh.tx, hh.ty, hh.tz]
  have eT := thT_eq et
  have hn : (thPol h).n1 ≤ 2 ^ 29 := by rw [thPol_n1]; exact_mod_cast thT_le h
  have hR : (pR rc rho).n1 ≤ 60 * 2 ^ 28 := by
    rw [n1, pR_s1, pR_s2, add_zero]; show |(rc : ℤ)| + |(rho : ℤ)| ≤ _
    rw [Nat.abs_cast, Nat.abs_cast]; exact_mod_cast H.rc2
  have G := ev_diff hx hy hz (gP_n1 cv hR b1 b2 d1 d2 d3 (rfl : co.v = co.v) (rfl : si.v = si.v) et hn)
  have g0 := absG_ge' (gP c ((tB B D).add (r2P c)) (uP B D co si) (vP B D co si) t) hx hy hz
  have hV := vP_b B D co si
  rw [b1, b2, d1, d2] at hV
  unfold endK at hk
  by_cases hsg : (if sg then (vP B D co si).a.x ≤ 0 else 0 ≤ (vP B D co si).a.x)
  · rw [if_pos hsg] at hk; omega
  rw [if_neg hsg] at hk
  simp only [b0, c0, d4, eT, errN_eq, devK_eq] at hk
  generalize absG (gP c ((tB B D).add (r2P c)) (uP B D co si) (vP B D co si) t) = g at *
  obtain ⟨sl, hsl⟩ : ∃ sl, sl = (vP B D co si).a.abs >>> 12 - (b.a1 + b.a2 + b.eY + (C.Rp * Num.thT h) >>> 28 + C.k0 + 1) := ⟨_, rfl⟩
  rw [← hsl] at hk
  have hk : k = Num.devK C.rl C.Rp (g + Num.errN b C (ptN idx) (Num.thT h) g) sl (Num.thT h / 2 ^ 18 + 2) := by rw [hk, Nat.shiftRight_eq_div_pow]
  rw [hk] at hk1 ⊢
  obtain ⟨α, r1, r2, r3, r4⟩ := NF.end_core H (sg := sg.toNat) t1 t2 t3 t4 hp (g := g) (two_scales (by simpa only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using G) g0) (fun s1 => slope_ge' H t1 t2 t3 t4 hV hsg hsl s1) hk1
  exact ⟨α, r1, r2, fun e => r3 (by rw [e]; rfl), fun e => r4 (by rw [e]; decide)⟩
end SigmaFifteen.Sx
