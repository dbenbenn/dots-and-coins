import Solutions.Sigma15.NumColS
/-!
# A piece of which only a small box and the area are known
-/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
noncomputable section
namespace SigmaFifteen.Num
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs Rule

/-- the area above a level, the edge being above it from `p` on -/
theorem area_tan {p q l : ℝ} (h0 : 0 ≤ p) (hpq : p ≤ q) (h1 : q ≤ Real.pi / 6) (hl : 0 < l) (hh : l ≤ 4 / 3) (hs : l ≤ sec2 p) :
    √3 * volume.real (Bin p q l (4 / 3)) = (Real.tan q - Real.tan p - l * (q - p)) / 2 := by
  rw [Bin_area h0 hpq h1 hl hh, intervalIntegral.integral_congr (g := fun u => (Real.cos u ^ 2)⁻¹ - l) fun u hu => by
    rw [Set.uIcc_of_le hpq] at hu
    rw [wid_eq_gp (sec2_le (h0.trans hu.1) (hu.2.trans h1))]
    exact max_eq_left (by linarith [sec2_mono h0 hu.1 (hu.2.trans h1)])]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := FF l) ?hd ?hi]
  · unfold FF; ring
  case hi =>
    refine ContinuousOn.intervalIntegrable fun u hu => ?_
    rw [Set.uIcc_of_le hpq] at hu
    exact ((sec2_deriv (cos_pos6 (h0.trans hu.1) (hu.2.trans h1))).continuousAt.sub continuousAt_const).continuousWithinAt
  case hd =>
    intro u hu
    rw [Set.uIcc_of_le hpq] at hu
    exact FF_deriv l (cos_pos6 (h0.trans hu.1) (hu.2.trans h1))

theorem tan_tab {tab a : ℕ} (ht : TabOK tab) (h : a ≤ 256) :
    (tnD (entry tab a) : ℝ) ≤ 2 ^ 39 * Real.tan (bin_ang a) ∧ 2 ^ 39 * Real.tan (bin_ang a) ≤ tnU (entry tab a) := by
  have t := ht a (h.trans_lt (by norm_num [NA]))
  have hc := cos_ge (ang_nn a) (ang_le h)
  have h3 : (1 : ℝ) ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
  refine tn_ok ?_ t.2.2.1 t.2.2.2 (sin_nn (ang_nn a) (ang_le h))
  have h1 := (abs_le.1 t.2.2.1).1
  unfold bin_ang at hc
  have : (268435458 : ℝ) ≤ ((entry tab a % 1073741824 : ℕ) : ℝ) := by linarith
  exact_mod_cast this

theorem ab_ok {tab p q uh l ld : ℕ} (ht : TabOK tab) (hq : q = p + 2 * uh) (h1 : q ≤ 256) (hd : 1 ≤ ld) (hl : 1 ≤ l) (hh : 3 * l ≤ 4 * ld) :
    (abD tab p q uh l ld : ℝ) ≤ 2 ^ 40 * √3 * volume.real (Bin (bin_ang p) (bin_ang q) (l / ld) (4 / 3)) ∧
    2 ^ 40 * √3 * volume.real (Bin (bin_ang p) (bin_ang q) (l / ld) (4 / 3)) ≤ abU tab p q uh l ld := by
  have hd' : (0 : ℝ) < ld := by exact_mod_cast hd
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hpq : p ≤ q := by omega
  have h43 : (l : ℝ) / ld ≤ 4 / 3 := by
    rw [div_le_div_iff₀ hd' (by norm_num)]
    have : ((3 * l : ℕ) : ℝ) ≤ ((4 * ld : ℕ) : ℝ) := by exact_mod_cast hh
    push_cast at this; linarith
  have hlp : 0 < (l : ℝ) / ld := by positivity
  unfold abD abU
  cases hb : cond (Nat.ble l ld) true (Nat.ble (levD l ld +' 1) (secD (entry tab p))) with
  | false =>
    rw [cond_false, cond_false]
    obtain ⟨a, b⟩ := gap_ok ht hpq h1 hlp h43
    exact ⟨b (sec2_le (ang_nn q) (ang_le h1)), a⟩
  | true =>
    rw [cond_true, cond_true]
    have hs : (l : ℝ) / ld ≤ sec2 (bin_ang p) := by
      cases hc : Nat.ble l ld with
      | true =>
        have : (l : ℝ) ≤ ld := by exact_mod_cast Nat.le_of_ble_eq_true hc
        refine ((div_le_one hd').2 this).trans ?_
        have := sec2_mono le_rfl (ang_nn p) (ang_le (hpq.trans h1))
        rwa [show sec2 0 = 1 by simp [sec2]] at this
      | false =>
      rw [hc, cond_false] at hb
      have hb : ((levD l ld + 1 : ℕ) : ℝ) ≤ secD (entry tab p) := by exact_mod_cast Nat.le_of_ble_eq_true hb
      push_cast at hb
      have : 2 ^ 40 * ((l : ℝ) / ld) ≤ 2 ^ 40 * sec2 (bin_ang p) := levD_lt.trans (hb.trans (secD_le ht (hpq.trans h1)))
      exact le_of_mul_le_mul_left this (by positivity)
    have v0 : 0 ≤ 2 ^ 40 * √3 * volume.real (Bin (bin_ang p) (bin_ang q) (l / ld) (4 / 3)) := by positivity
    have e : 2 ^ 40 * √3 * volume.real (Bin (bin_ang p) (bin_ang q) (l / ld) (4 / 3)) =
        2 ^ 39 * Real.tan (bin_ang q) - 2 ^ 39 * Real.tan (bin_ang p) - uh * (2 ^ 40 * (2 * Real.pi / NA)) * l / ld := by
      rw [mul_assoc, area_tan (ang_nn p) (ang_mono hpq) (ang_le h1) hlp h43 hs, ang_diff hpq, show q - p = 2 * uh by omega]; push_cast; ring
    obtain ⟨t1, t2⟩ := tan_tab ht (hpq.trans h1)
    obtain ⟨t3, t4⟩ := tan_tab ht h1
    have st := abs_le.1 step_near
    have hS : (1 : ℕ) ≤ STEP := by norm_num [STEP]
    have hk : 0 ≤ (uh : ℝ) := Nat.cast_nonneg _
    simp only [add', mul', sub', div']
    constructor
    · have b1 := bin_div_up (uh * (STEP + 1) * l) ld
      have b2 : uh * (2 ^ 40 * (2 * Real.pi / NA)) * l / ld ≤ ((uh * (STEP + 1) * l : ℕ) : ℝ) / ld := by push_cast; gcongr; linarith
      rcases le_total (tnU (entry tab p) + uh * (STEP + 1) * l / ld + 1) (tnD (entry tab q)) with h | h
      · rw [Nat.cast_sub h, Nat.cast_add, Nat.cast_add, Nat.cast_one, e]; linarith
      · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]; exact v0
    · have b1 : ((uh * (STEP - 1) * l / ld : ℕ) : ℝ) ≤ ((uh * (STEP - 1) * l : ℕ) : ℝ) / ld := Nat.cast_div_le
      have b2 : ((uh * (STEP - 1) * l : ℕ) : ℝ) / ld ≤ uh * (2 ^ 40 * (2 * Real.pi / NA)) * l / ld := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hS, Nat.cast_one]; gcongr; linarith
      have b3 := sub_ge (tnU (entry tab q)) (tnD (entry tab p) + uh * (STEP - 1) * l / ld)
      rw [Nat.cast_add] at b3
      rw [e]; linarith

/-- a point near the center: `r = Q0`, distance `ρ`, angle `v` from the center's direction `α` -/
theorem polar_near {ρ r d t α v x y D : ℝ} (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (h : |ρ - r| ≤ d) (hv : |v| ≤ t) (hx : |r * Real.cos α - x| ≤ 2) (hy : |r * Real.sin α - y| ≤ 2) (D0 : 0 ≤ D)
    (hD : d ^ 2 + r * (r + d) * t ^ 2 ≤ D ^ 2) : (ρ * Real.cos (α + v) - x) ^ 2 + (ρ * Real.sin (α + v) - y) ^ 2 ≤ (D + 3) ^ 2 := by
  have h1 := abs_le.1 h
  have e : (ρ * Real.cos (α + v) - r * Real.cos α) ^ 2 + (ρ * Real.sin (α + v) - r * Real.sin α) ^ 2 = (ρ - r) ^ 2 + 2 * (ρ * r) * (1 - Real.cos v) := by
    rw [Real.cos_add, Real.sin_add]
    linear_combination (ρ ^ 2 * Real.cos v ^ 2 + ρ ^ 2 * Real.sin v ^ 2 + r ^ 2 - 2 * ρ * r * Real.cos v) * Real.sin_sq_add_cos_sq α + ρ ^ 2 * Real.sin_sq_add_cos_sq v
  have c : 1 - Real.cos v ≤ t ^ 2 / 2 := by
    have := Real.one_sub_sq_div_two_le_cos (x := v)
    have : v ^ 2 ≤ t ^ 2 := sq_le_sq' (by linarith [(abs_le.1 hv).1]) (abs_le.1 hv).2
    linarith
  have hd : 0 ≤ d := (abs_nonneg _).trans h
  have k : (ρ * Real.cos (α + v) - r * Real.cos α) ^ 2 + (ρ * Real.sin (α + v) - r * Real.sin α) ^ 2 ≤ D ^ 2 := by
    rw [e]
    have a1 : (ρ - r) ^ 2 ≤ d ^ 2 := sq_le_sq' h1.1 h1.2
    have a2 : 2 * (ρ * r) * (1 - Real.cos v) ≤ 2 * (ρ * r) * (t ^ 2 / 2) := by gcongr
    have a3 : ρ * r * t ^ 2 ≤ (r + d) * r * t ^ 2 := by gcongr; linarith
    linarith
  have n1 := (cx_le D0).2 k
  have n2 : ‖(⟨r * Real.cos α - x, r * Real.sin α - y⟩ : ℂ)‖ ≤ 3 := (cx_le (by norm_num)).2 (by
    have := sq_le_sq' (abs_le.1 hx).1 (abs_le.1 hx).2; have := sq_le_sq' (abs_le.1 hy).1 (abs_le.1 hy).2; linarith)
  refine (cx_le (by positivity)).1 ?_
  have : (⟨ρ * Real.cos (α + v) - x, ρ * Real.sin (α + v) - y⟩ : ℂ) = ⟨ρ * Real.cos (α + v) - r * Real.cos α, ρ * Real.sin (α + v) - r * Real.sin α⟩ + ⟨r * Real.cos α - x, r * Real.sin α - y⟩ := by
    apply Complex.ext <;> simp
  rw [this]
  exact (norm_add_le _ _).trans (by linarith)

/-- the center -/
theorem ctr_ok {X E r : ℕ} {c : ℝ} (hE : 268435456 ≤ E) (hc : |(E : ℝ) - 2 ^ 28 - 2 ^ 28 * c| ≤ 1) (hh : adist (X * 268435456) (r * (E - 268435456)) + r ≤ 536870912) : |(r : ℝ) * c - X| ≤ 2 := by
  have hh : ((adist (X * 268435456) (r * (E - 268435456)) : ℕ) : ℝ) + r ≤ 536870912 := by exact_mod_cast hh
  rw [adist_cast, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hE] at hh
  push_cast at hh
  have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have a := abs_le.1 hc
  have a1 := mul_le_mul_of_nonneg_left a.1 r0
  have a2 := mul_le_mul_of_nonneg_left a.2 r0
  have b := abs_le.1 (show |(X : ℝ) * 268435456 - r * (E - 268435456)| ≤ 536870912 - r by linarith)
  rw [abs_le]; constructor <;> linarith [b.1, b.2]
/-- radius and angle -/
theorem dist_ok {r q uh D : ℕ} (h : q * q * U80 + r * (r + q) * (uh * (STEP + 1) * (uh * (STEP + 1))) ≤ D * D * U80) :
    (q : ℝ) ^ 2 + r * (r + q) * (uh * (2 * Real.pi / NA)) ^ 2 ≤ (D : ℝ) ^ 2 := by
  have st := abs_le.1 step_near
  have h := (Nat.cast_le (α := ℝ)).2 h
  rw [Nat.cast_add] at h
  simp only [Nat.cast_mul, U80_cast, Nat.cast_add, Nat.cast_one] at h
  have p0 : 0 ≤ 2 * Real.pi / NA := by have := Real.pi_pos; positivity
  generalize 2 * Real.pi / NA = t at *
  generalize (STEP : ℝ) = s at *
  have s0 : 2 ^ 40 * t ≤ s + 1 := by linarith
  have s1 : (uh : ℝ) * (2 ^ 40 * t) ≤ uh * (s + 1) := by gcongr
  have s2 : ((uh : ℝ) * (2 ^ 40 * t)) ^ 2 ≤ (uh * (s + 1)) ^ 2 := by gcongr
  have s3 : (r : ℝ) * (r + q) * ((uh : ℝ) * (2 ^ 40 * t)) ^ 2 ≤ r * (r + q) * (uh * (s + 1)) ^ 2 := by gcongr
  have : 0 < (2 : ℝ) ^ 40 * 2 ^ 40 := by positivity
  refine le_of_mul_le_mul_right ?_ this
  calc _ = (q : ℝ) * q * (2 ^ 40 * 2 ^ 40) + r * (r + q) * ((uh : ℝ) * (2 ^ 40 * t)) ^ 2 := by ring
    _ ≤ (q : ℝ) * q * (2 ^ 40 * 2 ^ 40) + r * (r + q) * (uh * (s + 1)) ^ 2 := by linarith
    _ ≤ _ := by linarith

/-- the numbers of a constant box -/
theorem cstBox_ok {tab uc uh : ℕ} {b : Box} (ht : TabOK tab) (huc : uc ≤ 256) (h : cstBox b (entry tab uc) uh = true) {S : Set (PQ × ℝ × ℝ)}
    (hp : ∀ η x y, (η, x, y) ∈ S → |x| ≤ 1 ∧ |y| ≤ 1 ∧ 1 ≤ nsq η ∧ nsq η < 4 / 3 ∧ η ∈ Hex)
    (hS : ∀ η x y, (η, x, y) ∈ S → |√(nsq η) - (ceP (bias b.Q) 0 : ℕ) / 2 ^ 28| ≤ (b.eq : ℝ) / 2 ^ 28 ∧ ∃ v, |v| ≤ uh * (2 * Real.pi / NA) ∧ η = circ √(nsq η) (bin_ang uc + v)) : b.OKS S := by
  simp only [cstBox, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hf, h0⟩, hN⟩, -⟩, ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩⟩ := h
  refine frmE_ok hf hp fun η x y hη => ?_
  obtain ⟨g1, v, hv, g2⟩ := hS η x y hη
  have h0 := Nat.eq_of_beq_eq_true h0; have hN := Nat.eq_of_beq_eq_true hN
  simp only [frmE, Bool.and_eq_true, Nat.ble_eq, add'] at hf h0 hN
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, f1⟩, f2⟩, f3⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hf
  have val : ∀ z : ℕ, lin1 z = 0 → quad2 z = 0 → ceN z 0 = 0 → eE z x y = (ceP z 0 : ℕ) := by
    intro z a1 a2 a3
    simp only [lin1, quad2, ceA, add'] at a1 a2
    simp only [eE, rowsE, ev2_cons, ev_cons, ceZ_eq, ev2_nil, ev_nil, a3, show ceP z 7 = 0 by omega, show ceN z 7 = 0 by omega, show ceP z 8 = 0 by omega, show ceN z 8 = 0 by omega,
      show ceP z 14 = 0 by omega, show ceN z 14 = 0 by omega, show ceP z 15 = 0 by omega, show ceN z 15 = 0 by omega, show ceP z 16 = 0 by omega, show ceN z 16 = 0 by omega]
    push_cast; ring
  rw [val _ (by omega) (by omega) (by omega), val _ (by omega) (by omega) (by omega), val _ (by omega) (by omega) (by omega)]
  refine ⟨?_, g1⟩
  obtain ⟨-, -, t3, t4⟩ := ht uc (huc.trans_lt (by norm_num [NA]))
  change |((entry tab uc % 1073741824 : ℕ) : ℝ) - 2 ^ 28 - 2 ^ 28 * Real.cos (bin_ang uc)| ≤ 1 at t3
  change |((entry tab uc / 1073741824 : ℕ) : ℝ) - 2 ^ 28 - 2 ^ 28 * Real.sin (bin_ang uc)| ≤ 1 at t4
  simp only [mod', div', Nat.ble_eq] at c1 c2
  simp only [mod', div', sub', mul', add', Nat.ble_eq] at c3 c4 c5 c6
  have kx := ctr_ok c1 t3 c3
  have ky := ctr_ok c2 t4 c4
  generalize ceP (bias b.Yx) 0 = X at *
  generalize ceP (bias b.Yy) 0 = Y at *
  generalize ceP (bias b.Q) 0 = r at *
  have hD := dist_ok c6
  have P := polar_near (ρ := 2 ^ 28 * √(nsq η)) (r := r) (d := b.eq) (Nat.cast_nonneg _) (by positivity) (by
    rw [show 2 ^ 28 * √(nsq η) - (r : ℝ) = 2 ^ 28 * (√(nsq η) - r / 2 ^ 28) by ring, abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ 2 ^ 28 * ((b.eq : ℝ) / 2 ^ 28) := by gcongr
      _ = _ := by ring) hv kx ky (Nat.cast_nonneg _) hD
  rw [Nat.cast_sub c5] at P
  have e1 : η.1 = √(nsq η) * Real.cos (bin_ang uc + v) := congrArg Prod.fst g2
  have e2 : √3 * η.2 = √(nsq η) * Real.sin (bin_ang uc + v) := by
    have := congrArg Prod.snd g2
    simp only [circ] at this
    rw [this, mul_div_cancel₀ _ (by positivity : (√3 : ℝ) ≠ 0)]
  rw [e1, e2]
  push_cast at P ⊢
  rw [show ((b.eY : ℝ) / 2 ^ 28) ^ 2 = (b.eY - 3 + 3) ^ 2 / (2 ^ 28) ^ 2 by rw [sub_add_cancel, div_pow], le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) P
  ring

/-- a law with independent coordinates -/
theorem law_indep {R : Set PQ} (hR : Region R) {f : PQ → PQ} (hf : Measurable f) {b : Box} (h : b.OKS {t | |t.2.1| ≤ 1 ∧ |t.2.2| ≤ 1 ∧ ∃ w ∈ R, t.1 = f w}) : LawOK R f b := by
  have := hR.isProbabilityMeasure
  refine ⟨PQ × (ℝ × ℝ), inferInstance, (nu R).prod U, fun z => f z.1, Prod.snd, _, inferInstance, ⟨hf.comp measurable_fst, measurePreserving_snd, ?_⟩, h, ?_⟩
  · have u : ∀ᵐ z ∂U, |z.1| ≤ 1 ∧ |z.2| ≤ 1 := by
      have m : ∀ᵐ x ∂u1, |x| ≤ 1 := by
        filter_upwards [ProbabilityTheory.ae_cond_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with x hx using abs_le.2 hx
      exact (Measure.quasiMeasurePreserving_fst.ae m).and (Measure.quasiMeasurePreserving_snd.ae m)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ProbabilityTheory.ae_cond_mem hR.meas), Measure.quasiMeasurePreserving_snd.ae u] with z h1 h2
    exact ⟨h2.1, h2.2, z.1, h1, rfl⟩
  · rw [show (fun z : PQ × ℝ × ℝ => f z.1) = f ∘ Prod.fst from rfl, ← Measure.map_map hf measurable_fst, measurePreserving_fst.map_eq]

theorem blob_ok {tab : ℕ} {b bM : Box} {uc uh la lb ld v0 v1 : ℕ} (ht : TabOK tab) (h : blobChk tab b bM uc uh la lb ld v0 v1 = true) :
    Region (binR (uc - uh) (uc + uh) la lb ld) ∧ (v0 : ℝ) ≤ 2 ^ 40 * √3 * volume.real (binR (uc - uh) (uc + uh) la lb ld) ∧ 2 ^ 40 * √3 * volume.real (binR (uc - uh) (uc + uh) la lb ld) ≤ v1 ∧
    LawOK (binR (uc - uh) (uc + uh) la lb ld) id b ∧ LawOK (binR (uc - uh) (uc + uh) la lb ld) unitPt bM := by
  simp only [blobChk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩ := h
  simp only [Nat.ble_eq, add', mul', sub'] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hd : (0 : ℝ) < ld := by exact_mod_cast h4
  have hla : (1 : ℝ) ≤ la / ld := by rw [le_div_iff₀ hd, one_mul]; exact_mod_cast h5
  have hlb : (la : ℝ) / ld ≤ lb / ld := by gcongr
  have hhi : (lb : ℝ) / ld ≤ 4 / 3 := by
    rw [div_le_div_iff₀ hd (by norm_num)]
    have : ((3 * lb : ℕ) : ℝ) ≤ ((4 * ld : ℕ) : ℝ) := by exact_mod_cast h7
    push_cast at this; linarith
  have q0 : (0 : ℝ) < la / ld := by linarith
  have pq : uc - uh ≤ uc + uh := by omega
  obtain ⟨A1, A2⟩ := ab_ok (p := uc - uh) (q := uc + uh) (uh := uh) (l := la) (ld := ld) ht (by omega) h3 h4 (h4.trans h5) (by omega)
  obtain ⟨B1, B2⟩ := ab_ok (p := uc - uh) (q := uc + uh) (uh := uh) (l := lb) (ld := ld) ht (by omega) h3 h4 (by omega) h7
  have hBin : binR (uc - uh) (uc + uh) la lb ld = Bin (bin_ang (uc - uh)) (bin_ang (uc + uh)) (la / ld) (lb / ld) := by unfold binR bin_ang; rfl
  have vol := Bin_lev (F := fun _ => 1) (C := 1) (ang_nn (uc - uh)) q0 measurable_const (by simp) (ang_le h3) hlb hhi
  simp only [setIntegral_const, smul_eq_mul, mul_one] at vol
  rw [vol, mul_add] at A1 A2
  rw [hBin]
  set B := Bin (bin_ang (uc - uh)) (bin_ang (uc + uh)) (la / ld) (lb / ld) with hB
  have h9' : (v0 : ℝ) + abU tab (uc - uh) (uc + uh) uh lb ld ≤ abD tab (uc - uh) (uc + uh) uh la ld := by exact_mod_cast h9
  have h10' : (abU tab (uc - uh) (uc + uh) uh la ld : ℝ) ≤ v1 + abD tab (uc - uh) (uc + uh) uh lb ld := by exact_mod_cast h10
  have h8' : (1 : ℝ) ≤ v0 := by exact_mod_cast h8
  have a0 : (v0 : ℝ) ≤ 2 ^ 40 * √3 * volume.real B := by linarith
  have memB := fun y => mem_Bin (y := y) (hi := (lb : ℝ) / ld) (ang_nn (uc - uh)) (ang_le h3) q0
  have reg : Region B := ⟨measurableSet_Bin _ _ _ _ (ang_nn _) (ang_le h3), fun y hy => hy.1, fun y hy => hla.trans hy.2.1, fun y hy => hy.2.2.1.trans_le hhi, fun h0 => by
    have : volume.real B = 0 := by rw [measureReal_def, h0]; rfl
    rw [this] at a0; linarith⟩
  have angv : ∀ w ∈ B, |SectorAux.dir w - bin_ang uc| ≤ uh * (2 * Real.pi / NA) := fun w hw => by
    have hh := ((memB w).1 hw).2.2.2.2
    have e1 := ang_diff (p := uc - uh) (q := uc) (by omega)
    have e2 := ang_diff (p := uc) (q := uc + uh) (by omega)
    rw [show uc - (uc - uh) = uh by omega] at e1
    rw [show uc + uh - uc = uh by omega] at e2
    rw [abs_le]; constructor <;> linarith [hh.1, hh.2]
  refine ⟨reg, a0, by linarith, law_indep reg measurable_id (cstBox_ok ht (by omega) h11 ?_ ?_), law_indep reg measurable_unitPt' (cstBox_ok ht (by omega) h13 ?_ ?_)⟩
  · rintro η x y ⟨hx, hy, w, hw, e⟩
    obtain rfl : η = w := e
    exact ⟨hx, hy, reg.lo _ hw, reg.hi _ hw, reg.hex hw⟩
  · rintro η x y ⟨hx, hy, w, hw, e⟩
    obtain rfl : η = w := e
    refine ⟨?_, SectorAux.dir η - bin_ang uc, angv η hw, by rw [add_sub_cancel]; exact SectorAux.circ_dir ((memB η).1 hw).2.2.2.1⟩
    simp only [radOK, Bool.and_eq_true, Nat.ble_eq, mul', add', sub', shl'] at h12
    obtain ⟨r1, r2⟩ := h12
    generalize ceP (bias b.Q) 0 = r at *
    have n1 := reg.lo _ hw
    have low : ((r : ℝ) - b.eq) / 2 ^ 28 ≤ √(nsq η) := by
      have s := sub_ge r b.eq
      refine le_trans (b := ((r - b.eq : ℕ) : ℝ) / 2 ^ 28) (by gcongr) (Real.le_sqrt_of_sq_le ?_)
      refine le_trans ?_ hw.2.1
      rw [div_pow, div_le_div_iff₀ (by positivity) hd]
      have := (Nat.cast_le (α := ℝ)).2 r1
      push_cast at this ⊢
      linarith
    have up : √(nsq η) ≤ ((r : ℝ) + b.eq) / 2 ^ 28 := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [div_pow]
      cases hc : Nat.ble (lb * 2 ^ 56) ((r + b.eq) * (r + b.eq) * ld) with
      | true =>
        have := (Nat.cast_le (α := ℝ)).2 (Nat.le_of_ble_eq_true hc)
        refine hw.2.2.1.le.trans ?_
        rw [div_le_div_iff₀ hd (by positivity)]
        push_cast at this ⊢
        linarith
      | false =>
        rw [hc, cond_false, Nat.ble_eq] at r2
        have := (Nat.cast_le (α := ℝ)).2 r2
        have s := secU_ge ht h3
        have hh := (memB η).1 hw
        have m := sec2_mono ((ang_nn _).trans hh.2.2.2.2.1) hh.2.2.2.2.2.le (ang_le h3)
        have n2 : nsq η ≤ sec2 (SectorAux.dir η) := by
          have cp := cos_pos6 ((ang_nn _).trans hh.2.2.2.2.1) (hh.2.2.2.2.2.le.trans (ang_le h3))
          have f := SectorAux.fst_le_of_Hex hh.1
          rw [SectorAux.circ_dir hh.2.2.2.1] at f
          simp only [circ] at f
          have f2 : (√(nsq η) * Real.cos (SectorAux.dir η)) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) f
          rw [mul_pow, Real.sq_sqrt (by linarith)] at f2
          unfold sec2; rw [← one_div, le_div_iff₀ (by positivity)]; exact f2
        rw [le_div_iff₀ (by positivity)]
        push_cast at this
        have : 2 ^ 40 * nsq η * 65536 ≤ (r + b.eq) * (r + b.eq) := by linarith
        linarith
    rw [abs_le]; constructor
    · have : ((r : ℝ) - b.eq) / 2 ^ 28 = r / 2 ^ 28 - b.eq / 2 ^ 28 := sub_div _ _ _
      linarith
    · have : ((r : ℝ) + b.eq) / 2 ^ 28 = r / 2 ^ 28 + b.eq / 2 ^ 28 := add_div _ _ _
      linarith
  · rintro η x y ⟨hx, hy, w, hw, e⟩
    dsimp only at hx hy e
    subst e
    have hh := ((memB w).1 hw).2.2.2.2
    exact ⟨hx, hy, (unitPt_nsq w).ge, by rw [unitPt_nsq]; norm_num, unitPt_hex ((ang_nn _).trans hh.1) (hh.2.le.trans (ang_le h3))⟩
  · rintro η x y ⟨hx, hy, w, hw, e⟩
    dsimp only at e
    subst e
    refine ⟨?_, SectorAux.dir w - bin_ang uc, angv w hw, by rw [add_sub_cancel, unitPt_nsq, Real.sqrt_one]; rfl⟩
    rw [Nat.eq_of_beq_eq_true h14, unitPt_nsq, Real.sqrt_one, show (1 : ℝ) - ((268435456 : ℕ) : ℝ) / 2 ^ 28 = 0 by norm_num, abs_zero]; positivity
end SigmaFifteen.Num
