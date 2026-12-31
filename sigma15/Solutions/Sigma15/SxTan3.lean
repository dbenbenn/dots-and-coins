import Solutions.Sigma15.SxTan2
import Solutions.Sigma15.SxGeo6
/-!
# Up to 16384 tiles: A tangent arc: `tanA` at one point
Copy of `NumTan3.lean` for the unit and the accumulators of `SxDef.lean`, made by `native/pairs/clone`.
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.NF
open SigmaFifteen.Num hiding sq
open SigmaFourteen Arcs Pol

/-- the arc as a function of the turn from the table angle -/
theorem arc_real {r R ω g₀ c : ℝ} {G : ℝ → ℝ} (hr : 0 < r) (hR : 0 < R) (hG : ∀ t, G t = g₀ + 2 * r * ((Real.cos t - 1) * -(R * Real.cos ω) + Real.sin t * -(R * Real.sin ω)))
    (hc : c = -(g₀ / (r * R)) + 2 * (1 - Real.cos ω)) (hb : |c| ≤ 1 / 8) :
    ∃ H, H < 1 / 2 ∧ c ≤ H ∧ H ≤ c + c ^ 2 / 11 ∧ ∀ t : ℝ, G t ≤ 0 ↔ ∃ m : ℤ, (t - ω - m * (2 * Real.pi)) ^ 2 ≤ H := by
  obtain ⟨H, h1, h2, h3, h4⟩ := arc_sq (κ := 1 - c / 2) (by ring) hb
  refine ⟨H, h1, h2, h3, fun t => ?_⟩
  rw [← h4 (t - ω)]
  have k : 0 < r * R := mul_pos hr hR
  have e : G t = 2 * (r * R) * ((1 - c / 2) - Real.cos (t - ω)) := by
    rw [hG, hc, Real.cos_sub]; field_simp; ring
  rw [e]
  constructor
  · intro h; by_contra hh
    have := mul_pos (mul_pos two_pos k) (sub_pos.2 (not_le.1 hh)); linarith
  · intro h; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

theorem unit_mem' : 1 ≤ 2 * Real.pi * 2 ^ 40 / TU ∧ 2 * Real.pi * 2 ^ 40 / TU ≤ 1 + 7 / 10 ^ 10 := by
  refine ⟨unit_mem.1, ?_⟩
  have h2 := Real.pi_lt_d20
  have e : (TU : ℝ) = 6908435300352 := by rw [TU_eq]; norm_num [NA, STEP]
  rw [e, div_le_iff₀ (by norm_num)]; norm_num at h2 ⊢; linarith

/-- the range of a polynomial of scale `2 ^ 56`, at scale `2 ^ 28` -/
theorem ctr28 {z : ℕ} {W v k : ℝ} (h1 : ((rngC z : ℝ) - 5 * c0) - rngR z ≤ 2 * v) (h2 : 2 * v ≤ ((rngC z : ℝ) - 5 * c0) + rngR z) (hW : |W - v / 2 ^ 56| ≤ k / 2 ^ 28) :
    |2 ^ 28 * W - (if rngC z < 5 *' c0 then -1 else 1) * ((adist (rngC z) (5 *' c0) >>' 29 : ℕ) : ℝ)| ≤ ((rngR z >>' 29 : ℕ) : ℝ) + k + 2 := by
  have d : ((adist (rngC z) (5 *' c0) : ℕ) : ℝ) = |(rngC z : ℝ) - 5 * c0| := by
    have : ((adist (rngC z) (5 *' c0) : ℤ) : ℝ) = ((|((rngC z : ℕ) : ℤ) - ((5 *' c0 : ℕ) : ℤ)| : ℤ) : ℝ) := by rw [geo_adist_cast]
    rw [mul', Int.cast_natCast] at this; push_cast at this; exact this
  have a1 := shr_le (adist (rngC z) (5 *' c0)) 29; have a2 := shr_ge (adist (rngC z) (5 *' c0)) 29; have a3 := shr_ge (rngR z) 29
  have hs : (rngC z < 5 *' c0) ↔ (rngC z : ℝ) < 5 * c0 := by rw [← Nat.cast_lt (α := ℝ), mul', Nat.cast_mul]; norm_num
  rw [d] at a1 a2
  generalize ((adist (rngC z) (5 *' c0) >>' 29 : ℕ) : ℝ) = T at *
  generalize ((rngR z >>' 29 : ℕ) : ℝ) = ρ at *
  simp only [hs]
  generalize (c0 : ℝ) = c at *
  have w := abs_le.1 hW
  have w1 : -k ≤ 2 ^ 28 * W - v / 2 ^ 28 ∧ 2 ^ 28 * W - v / 2 ^ 28 ≤ k := by
    obtain ⟨w1, w2⟩ := w
    constructor <;> norm_num at w1 w2 ⊢ <;> linarith
  split_ifs with h
  · rw [abs_of_neg (by linarith)] at a1 a2
    rw [abs_le]; constructor <;> norm_num at a1 a2 a3 w1 ⊢ <;> linarith
  · rw [abs_of_nonneg (by linarith)] at a1 a2
    rw [abs_le]; constructor <;> norm_num at a1 a2 a3 w1 ⊢ <;> linarith

theorem tanA_eq (b : Box) (C : Cell) (a z zU zV : ℕ) : ∃ ek uc ur vc vr Rlo Rh eg w gm Rhi l1 l0 dl : ℕ, ek = b.eY +' C.k0 +' 4 ∧ uc = (adist (rngC zU) (5 *' c0)) >>' 29 +' 1 ∧ ur = rngR zU >>' 29 +' ek ∧
    vc = (adist (rngC zV) (5 *' c0)) >>' 29 ∧ vr = rngR zV >>' 29 +' ek ∧ Rlo = uc -' ur ∧ Rh = uc +' ur ∧ eg = errG b C 0 (absG z) ∧ w = ((vc +' vr) <<' 40) /' Rlo +' 1 ∧ gm = absG z +' eg ∧
    Rhi = Rh +' ((Rh *' w) >>' 40 *' w) >>' 40 +' 2 ∧ l1 = (1 <<' 96) /' (C.rl *' Rlo) +' 1 ∧ l0 = (1 <<' 96) /' (C.rp *' Rhi) ∧ dl = (l1 -' l0) /' 2 +' 1 ∧
    tanA b C a z zU zV = tanT z eg gm (l0 +' dl) dl w (cond (Nat.blt (rngC zV) (5 *' c0)) (a *' STEP +' (vc <<' 40) /' Rlo) (a *' STEP -' (vc <<' 40) /' Rlo))
          ((vr <<' 40) /' Rlo +' (vc <<' 40) /' Rlo -' (vc <<' 40) /' Rhi +' (w *' w *' w) /' (5 <<' 80) +' 160)
          (Nat.blt (rngC zU +' 2 *' ur <<' 28) (5 *' c0) && Nat.blt (1 <<' 27) Rlo && Nat.ble w (1 <<' 37) && Nat.ble gm (1 <<' 28) && Nat.ble ((vc <<' 40) /' Rlo) (a *' STEP)) := by
  unfold tanA
  generalize 5 *' c0 = k
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

section
variable {tab : ℕ} {b : Box} {C : Cell} {idx : ℕ} {η : PQ} {x y : ℝ} {Px Py Pq : Pol} {rc rho : ℕ} {i j : ℤ}
/-- the value of `G` at the table angle against the packed polynomial, with the error of the code -/
theorem Ctx.value (H : Ctx b C idx η x y Px Py Pq rc rho i j) {c s : ℤ} {a q : ℕ} (hc : |c| ≤ 2 ^ 28) (hs : |s| ≤ 2 ^ 28)
    (hc' : |(c : ℝ) / 2 ^ 28 - Real.cos (tang a)| ≤ 1 / 2 ^ 28) (hs' : |(s : ℝ) / 2 ^ 28 - Real.sin (tang a)| ≤ 1 / 2 ^ 28) {P : Pol}
    (hP : P = pG rc rho (pT ((2 * i + j) * 2 ^ 28) (j * S3) (ptN idx) rc rho Px Py) (cst 0) (pU ((2 * i + j) * 2 ^ 28) (j * S3) c s Px Py) (pV ((2 * i + j) * 2 ^ 28) (j * S3) c s Px Py))
    (hq : Rq q P) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    P.n1 < 2 ^ 157 ∧ |P.ev x y (2 * p - 1) / 2 ^ 140| ≤ (absG (bias q) : ℝ) / 2 ^ 28 ∧ |GG (C.rr p) (tang a) (ptL idx) η - P.ev x y (2 * p - 1) / 2 ^ 140| ≤ (errG b C 0 (absG (bias q)) : ℝ) / 2 ^ 28 := by
  have hx := H.hx; have hy := H.hy
  have hn : (cst 0).n1 ≤ ((0 : ℕ) : ℤ) := by rw [n1_cst]; simp
  have nG : P.n1 < 2 ^ 157 := by rw [hP]; exact H.n1_G hc hs hn (by norm_num)
  have ab := absG_ge hq nG hx hy (two_sub_one hp)
  refine ⟨nG, ab, ?_⟩
  obtain ⟨w, gY, w0, w1, w2, w3, w4⟩ := H.near hc hs hc' hs' (s2_cst 0) hn (by norm_num) hp (v := P.ev x y (2 * p - 1) / 2 ^ 140) (by rw [hP])
  rw [ev_cst, Int.cast_zero, zero_div, add_zero] at w2 w4
  have he := nonneg_e b; have he1 := H.e16
  generalize P.ev x y (2 * p - 1) / 2 ^ 140 = v at *
  generalize absG (bias q) = g at *
  have E := errG_ge b C 0 g
  have a1 := abs_le.1 ab; have a2 := abs_le.1 w1
  have g0 : (0 : ℝ) ≤ (g : ℝ) / 2 ^ 28 := by positivity
  have E0 : (0 : ℝ) ≤ (errA b C 0 : ℝ) / 2 ^ 28 := by positivity
  have := w_le (w := w) (S := (g : ℝ) / 2 ^ 28 + errA b C 0 / 2 ^ 28) (by positivity) (by linarith)
  have := mul_le_mul_of_nonneg_left this he
  have a3 := abs_le.1 w2
  rw [abs_le]; constructor <;> linarith
end
end SigmaFifteen.NF
