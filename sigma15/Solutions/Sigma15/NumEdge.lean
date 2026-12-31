import Solutions.Sigma15.NumEdge6
/-!
# The integer checker: pieces cut by the hexagon, directions alone (`M`), and areas

`edgeChk`, `unitChk` are in `NumEdgeS.lean`; `unitPt`, `fM_unit_ae`, `dM_unit` (`M` is `N` for the point of the unit circle, up to a null set of angles) in `NumEdge6.lean`.
-/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
noncomputable section
namespace SigmaFifteen.Num
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs Rule

/-- directions `[uc - uh, uc + uh)` (table angles), from the level `la / ld` to the edge of the hexagon -/
def edgeR (uc uh la ld : ℕ) : Set PQ := Bin (2 * Real.pi * ((uc : ℝ) - uh) / NA) (2 * Real.pi * ((uc : ℝ) + uh) / NA) (la / ld) (4 / 3)

/-- the half angles are in the sector -/
theorem ang_ok {uc uh : ℕ} (h1 : 1 ≤ uh) (h2 : uh ≤ uc) (h3 : uc + uh ≤ 256) : 0 ≤ 2 * Real.pi * ((uc : ℝ) - uh) / NA ∧ 2 * Real.pi * ((uc : ℝ) + uh) / NA ≤ Real.pi / 6 ∧
    2 * Real.pi * ((uc : ℝ) - uh) / NA < 2 * Real.pi * ((uc : ℝ) + uh) / NA := by
  have hp := Real.pi_pos
  have hN : (NA : ℝ) = 3072 := by norm_num [NA]
  have r1 : (1 : ℝ) ≤ uh := by exact_mod_cast h1
  have r2 : (uh : ℝ) ≤ uc := by exact_mod_cast h2
  have r3 : (uc : ℝ) + uh ≤ 256 := by exact_mod_cast h3
  rw [hN]
  refine ⟨div_nonneg (mul_nonneg (by positivity) (by linarith)) (by norm_num), ?_, div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) (by positivity)) (by norm_num)⟩
  rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith

/-- a constant distance `1` -/
theorem one_ok {Q : ℕ} (h1 : ceP Q 0 = 268435456) (h2 : ceN Q 0 +' (lin1 Q +' quad2 Q) = 0) (x y : ℝ) : eE Q x y = 2 ^ 28 := by
  simp only [lin1, quad2, ceA, add', Nat.add_eq_zero_iff] at h2
  obtain ⟨a0, ⟨⟨a1, a2⟩, a3, a4⟩, ⟨⟨a5, a6⟩, a7, a8⟩, a9, a10⟩ := h2
  simp only [eE, rowsE, ev2_cons, ev_cons, ceZ_eq, ev2_nil, ev_nil, h1, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]
  norm_num
theorem unitPt_hex {y : PQ} (h0 : 0 ≤ SectorAux.dir y) (h1 : SectorAux.dir y ≤ Real.pi / 6) : unitPt y ∈ Hex := by
  rw [unitPt, SectorAux.circ_mem_Hex_iff zero_le_one h0 h1, one_mul]; exact Real.cos_le_one _

/-- **The check of a cut piece is sound.** -/
theorem edge_ok {tab : ℕ} {b bM : Box} {uc uh la ld v0 v1 : ℕ} {H : EdgeH} (ht : TabOK tab) (h : edgeChk tab b bM uc uh la ld v0 v1 H = true) :
    Region (edgeR uc uh la ld) ∧ (v0 : ℝ) ≤ 2 ^ 40 * √3 * volume.real (edgeR uc uh la ld) ∧ 2 ^ 40 * √3 * volume.real (edgeR uc uh la ld) ≤ v1 ∧
    ∃ φ S SM, Law (nu (edgeR uc uh la ld)) S id φ ∧ b.OKS S ∧ Law (nu (edgeR uc uh la ld)) SM unitPt φ ∧ bM.OKS SM := by
  simp only [edgeChk, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, hA⟩, ⟨c1, c2⟩, hC⟩ := h
  have h3 : uc + uh ≤ 256 := h3
  have hNA : NA = 3072 := rfl
  have hp := Real.pi_pos
  obtain ⟨g0, g1, g01⟩ := ang_ok h1 h2 h3
  obtain ⟨u0, hu0⟩ : ∃ u, u = 2 * Real.pi * ((uc : ℝ) - uh) / NA := ⟨_, rfl⟩
  obtain ⟨u1, hu1⟩ : ∃ u, u = 2 * Real.pi * ((uc : ℝ) + uh) / NA := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ a, a = 2 * Real.pi * (uc : ℝ) / NA := ⟨_, rfl⟩
  have e0 : α - 2 * Real.pi * uh / NA = u0 := by rw [hα, hu0]; ring
  have e1 : α + 2 * Real.pi * uh / NA = u1 := by rw [hα, hu1]; ring
  rw [← hu0] at g0 g01; rw [← hu1] at g1 g01
  have uh0 : 0 ≤ 2 * Real.pi * uh / NA := by positivity
  obtain ⟨T, hT⟩ : ∃ T, T = ((entry tab uc /' 1073741824 -' 268435456) <<' 40) /' (entry tab uc %' 1073741824 -' 268435456) := ⟨_, rfl⟩
  rw [← hT] at hC
  obtain ⟨V, hV⟩ : ∃ V, V = addL [Int.ofNat T] H.nu := ⟨_, rfl⟩
  rw [← hV] at hC
  simp only [edgeC, Bool.and_eq_true] at hC
  obtain ⟨tc, ⟨⟨⟨⟨f1, f2⟩, q1⟩, q2⟩, pM⟩, hq, pP⟩ := hC
  have q1 := Nat.eq_of_beq_eq_true q1; have q2 := Nat.eq_of_beq_eq_true q2
  -- the center
  obtain ⟨t1, -, t3, t4⟩ := ht uc (by omega)
  have T3 : 3 * T ≤ 2 * U40 := by
    simp only [tanChk, Bool.and_eq_true, Nat.ble_eq] at tc
    exact tc.1.1.1.1.2
  rw [← hα] at t3 t4
  rw [mod'] at c1; rw [div'] at c2
  have ac := center_ok (α := α) hT (by rw [mod', sub']; exact Nat.le_sub_of_add_le c1) (by rw [mod', sub']; exact (Nat.sub_le _ _).trans (t1.trans (by norm_num))) T3
    (by rw [mod', sub', Nat.cast_sub (le_trans (by norm_num) c1)]; refine le_trans (le_of_eq ?_) t3; norm_num)
    (by rw [div', sub', Nat.cast_sub c2]; refine le_trans (le_of_eq ?_) t4; norm_num) (by linarith) (by linarith)
  have K := tanChk_ok (uh := uh) h4 ac tc
  rw [e0, e1] at K
  have l0 : (0 : ℝ) < ld := by exact_mod_cast h4
  obtain ⟨L, hL⟩ : ∃ L, L = (la : ℝ) / ld := ⟨_, rfl⟩
  have L1 : 1 ≤ L := by rw [hL, one_le_div l0]; exact_mod_cast h5
  have Km0 := K.m0; have Km1 := K.m1; have Kn := K.near
  rw [← hL] at Km0 Kn
  have m00 : (0 : ℝ) ≤ H.m0 / 2 ^ 40 := div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _)
  have tr : ∀ u, u0 ≤ u → u ≤ u1 → 0 < Real.cos u ∧ (H.m0 : ℝ) / 2 ^ 40 ≤ Real.tan u ∧ Real.tan u ≤ H.m1 / 2 ^ 40 := fun u a b' => by
    have t : Real.arctan (Real.tan u) = u := Real.arctan_tan (by linarith) (by linarith)
    refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩, ?_, ?_⟩ <;> rw [← Real.arctan_strictMono.le_iff_le, t]
    · exact K.t0.trans a
    · exact b'.trans K.t1
  have hw : L < (Real.cos u0 ^ 2)⁻¹ := by
    obtain ⟨a, b', -⟩ := tr u0 le_rfl g01.le
    rw [inv_cos_sq a]; have := pow_le_pow_left₀ m00 b' 2; linarith
  obtain ⟨reg, vol, φ, hφ, pt⟩ := edge_law g0 g01 g1 L1 hw
  have eR : edgeR uc uh la ld = Bin u0 u1 L (4 / 3) := by rw [edgeR, ← hu0, ← hu1, ← hL]
  have := reg.isProbabilityMeasure
  -- the area
  obtain ⟨-, -, a3, a4⟩ := ht (uc - uh) (by omega)
  obtain ⟨-, -, b3, b4⟩ := ht (uc + uh) (by omega)
  rw [Nat.cast_sub h2, ← hu0] at a3 a4
  rw [Nat.cast_add, ← hu1] at b3 b4
  have ar := arChk_ok hA h4 (u0 := u0) (u1 := u1) (by rw [← e0, ← e1]; ring) a3 a4 (Real.sin_nonneg_of_nonneg_of_le_pi g0 (by linarith)) b3 b4
    (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  rw [← hL, ← vol] at ar
  -- one point
  have key : ∀ y ∈ Bin u0 u1 L (4 / 3), |(φ y).1| ≤ 1 ∧ |(φ y).2| ≤ 1 ∧ 0 < y.1 ∧ (u0 ≤ SectorAux.dir y ∧ SectorAux.dir y ≤ u1) ∧
      |ev V (φ y).1 / 2 ^ 40 - Real.tan (SectorAux.dir y)| ≤ (H.et : ℝ) / 2 ^ 40 ∧
      2 * nsq y = L * (1 - (φ y).2) + (1 + Real.tan (SectorAux.dir y) ^ 2) * (1 + (φ y).2) := fun y hy => by
    obtain ⟨x1, x2, x3, x4, x5, x6⟩ := pt y hy
    exact ⟨x1, x2, x3, ⟨x4.1, x4.2.le⟩, Kn _ _ x4.1 x4.2.le x1 x5, x6⟩
  have L2 : L ≤ 13 / 9 := by
    have r := (K.rng 0 (by simp)).1.trans (K.rng 0 (by simp)).2
    have := pow_le_pow_left₀ m00 (r.trans Km1) 2; linarith
  rw [eR]
  refine ⟨reg, by linarith [ar.1], by linarith [ar.2], φ, {t | t.1 ∈ Bin u0 u1 L (4 / 3) ∧ t.2 = φ t.1}, {t | ∃ y ∈ Bin u0 u1 L (4 / 3), t.1 = unitPt y ∧ t.2 = φ y}, ⟨measurable_id, hφ, ?_⟩, ?_,
    ⟨measurable_unitPt', hφ, ?_⟩, ?_⟩
  · filter_upwards [ProbabilityTheory.ae_cond_mem reg.meas] with y hy
    exact ⟨hy, rfl⟩
  · refine frmE_ok f1 ?_ ?_
    · rintro η x y ⟨hy, hx⟩
      have hx1 : x = (φ η).1 := congrArg Prod.fst hx
      have hx2 : y = (φ η).2 := congrArg Prod.snd hx
      clear hx
      subst hx1 hx2
      obtain ⟨x1, x2, -⟩ := key η hy
      exact ⟨x1, x2, reg.lo η hy, reg.hi η hy, reg.hex hy⟩
    · rintro η x y ⟨hy, hx⟩
      have hx1 : x = (φ η).1 := congrArg Prod.fst hx
      have hx2 : y = (φ η).2 := congrArg Prod.snd hx
      clear hx
      subst hx1 hx2
      change η ∈ Bin u0 u1 L (4 / 3) at hy
      obtain ⟨x1, x2, x3, x4, x5, x6⟩ := key η hy
      obtain ⟨u, hu⟩ : ∃ u, u = SectorAux.dir η := ⟨_, rfl⟩
      rw [← hu] at x4 x5 x6
      obtain ⟨c0, ta, tb⟩ := tr u x4.1 x4.2
      have ec := inv_cos_sq c0
      obtain ⟨x, hxx⟩ : ∃ x, x = (φ η).1 := ⟨_, rfl⟩
      obtain ⟨w, hww⟩ : ∃ w, w = (φ η).2 := ⟨_, rfl⟩
      change (η.1 - eE _ (φ η).1 (φ η).2 / 2 ^ 28) ^ 2 + (√3 * η.2 - eE _ (φ η).1 (φ η).2 / 2 ^ 28) ^ 2 ≤ _ ∧ |√(nsq η) - eE _ (φ η).1 (φ η).2 / 2 ^ 28| ≤ _
      rw [← hxx] at x1 x5 ⊢; rw [← hww] at x2 x6 ⊢
      have w1 := abs_le.1 x2
      have n1 := reg.lo η hy
      have r := K.rng x x1
      obtain ⟨v, hv⟩ : ∃ v, v = ev V x / 2 ^ 40 := ⟨_, rfl⟩
      have σv : ev2 [addL (smL ld (onep V)) [Int.ofNat (la *' U80)], addL (smL ld (onep V)) [Int.neg (Int.ofNat (la *' U80))]] x w =
          ((2 *' ld : ℕ) : ℝ) * (2 ^ 40 * 2 ^ 40) * (L * (1 - w) / 2 + (1 + w) / 2 * (1 + (ev V x / 2 ^ 40) ^ 2)) := by
        rw [ev2_cons, ev2_one, ev_addL, ev_addL, ev_smL, ev_one, ev_one, ev_onep, show Int.neg (Int.ofNat (la *' U80)) = -((la * U80 : ℕ) : ℤ) from rfl,
          show Int.ofNat (la *' U80) = ((la * U80 : ℕ) : ℤ) from rfl, mul', hL]
        push_cast
        rw [U80_cast]; field_simp; ring
      have A0 : 0 ≤ L * (1 - w) / 2 := by have : 0 ≤ 1 - w := by linarith
                                          positivity
      have B0 : 0 ≤ (1 + w) / 2 := by linarith
      have w0 : 0 ≤ 1 - w := by linarith
      have A2 : L * (1 - w) / 2 ≤ 13 / 9 := by have := mul_le_mul_of_nonneg_right L2 w0; linarith
      have A1 : 1 ≤ L * (1 - w) / 2 + (1 + w) / 2 := by have := mul_le_mul_of_nonneg_right L1 w0; linarith
      have τ0 := m00.trans ta
      have cs : η = circ √(nsq η) u := by rw [hu]; exact SectorAux.circ_dir x3
      have c1' : η.1 = √(nsq η) * Real.cos u := congrArg Prod.fst cs
      have c2' : √3 * η.2 = Real.tan u * η.1 := by
        have : η.2 = √(nsq η) * Real.sin u / √3 := congrArg Prod.snd cs
        rw [this, c1', Real.tan_eq_sin_div_cos]; field_simp
      have ξ2 : η.1 ^ 2 = L * (1 - w) / 2 / (1 + Real.tan u ^ 2) + (1 + w) / 2 := by
        rw [c1', mul_pow, Real.sq_sqrt (by linarith), ← inv_inv (Real.cos u ^ 2), ec, show nsq η = L * (1 - w) / 2 + (1 + w) / 2 * (1 + Real.tan u ^ 2) by linarith]
        field_simp
      refine ⟨?_, ?_⟩
      · rw [c2']
        exact pChk_ok pP (by rw [mul']; omega) x1 x2 σv r Km1 ⟨τ0, tb.trans Km1⟩ x5 A0 A2 B0 A1 x3.le ξ2 (SectorAux.fst_le_of_Hex (reg.hex hy))
      · refine qChk_ok hq (by rw [mul']; omega) x1 x2 σv n1 ?_
        have : L * (1 - w) / 2 + (1 + w) / 2 * (1 + (ev V x / 2 ^ 40) ^ 2) - nsq η = (1 + w) / 2 * ((ev V x / 2 ^ 40 + Real.tan u) * (ev V x / 2 ^ 40 - Real.tan u)) := by linarith
        have s0 : 0 ≤ ev V x / 2 ^ 40 + Real.tan u := add_nonneg (m00.trans r.1) τ0
        rw [this, abs_mul, abs_mul, abs_of_nonneg B0, abs_of_nonneg s0]
        refine (mul_le_of_le_one_left (by positivity) (by linarith)).trans ?_
        exact mul_le_mul (by linarith [r.2]) x5 (abs_nonneg _) (mul_nonneg zero_le_two (m00.trans (r.1.trans r.2)))
  · filter_upwards [ProbabilityTheory.ae_cond_mem reg.meas] with y hy
    exact ⟨y, hy, rfl, rfl⟩
  · refine frmE_ok f2 ?_ ?_
    · rintro η x y ⟨z, hz, h, hx⟩
      have hx1 : x = (φ z).1 := congrArg Prod.fst hx
      have hx2 : y = (φ z).2 := congrArg Prod.snd hx
      clear hx
      subst hx1 hx2
      obtain ⟨x1, x2, -, x4, -⟩ := key z hz
      change η = unitPt z at h
      rw [h]
      exact ⟨x1, x2, (unitPt_nsq z).ge, by rw [unitPt_nsq]; norm_num, unitPt_hex (g0.trans x4.1) (x4.2.trans g1)⟩
    · rintro η x y ⟨z, hz, h, hx⟩
      have hx1 : x = (φ z).1 := congrArg Prod.fst hx
      have hx2 : y = (φ z).2 := congrArg Prod.snd hx
      clear hx
      subst hx1 hx2
      obtain ⟨x1, x2, -, x4, x5, -⟩ := key z hz
      change η = unitPt z at h
      obtain ⟨c0, ta, tb⟩ := tr _ x4.1 x4.2
      have ec := inv_cos_sq c0
      have e2 : √3 * η.2 = Real.tan (SectorAux.dir z) * η.1 := by
        rw [h, Real.tan_eq_sin_div_cos]; simp only [unitPt, circ]; field_simp
      have e3 : η.1 = Real.cos (SectorAux.dir z) := by rw [h]; simp only [unitPt, circ, one_mul]
      refine ⟨?_, ?_⟩
      · rw [e2]
        refine pChk_ok (A := 1) (B := 0) pM one_pos x1 x2 ?_ (K.rng _ x1) Km1 ⟨m00.trans ta, tb.trans Km1⟩ x5 zero_le_one (by norm_num) le_rfl (by norm_num) (by rw [e3]; exact c0.le) ?_ (by rw [e3]; exact Real.cos_le_one _)
        · rw [ev2_one, ev_one, Int.ofNat_eq_natCast, Int.cast_natCast, U80_cast]; norm_num
        · rw [e3, add_zero, one_div, ← ec, inv_inv]
      · rw [one_ok q1 q2, h, unitPt_nsq, Real.sqrt_one, div_self (by norm_num), sub_self, abs_zero]; exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _)

/-- **The boxes of a full piece**: its points and their directions. -/
theorem full_ok {tab : ℕ} {b bM : Box} {uc uh la lb ld : ℕ} (ht : TabOK tab) (h : regChk tab uc uh la lb ld = true) (hb : boxChk tab b uc uh la lb ld = true)
    (hM : unitChk tab bM uc uh = true) :
    Region (regN uc uh la lb ld).R ∧ √3 * volume.real (regN uc uh la lb ld).R = ((lb : ℝ) / ld - la / ld) * (2 * Real.pi * (2 * uh) / NA) / 2 ∧
    ∃ φ S SM, Law (nu (regN uc uh la lb ld).R) S id φ ∧ b.OKS S ∧ Law (nu (regN uc uh la lb ld).R) SM unitPt φ ∧ bM.OKS SM := by
  have G := regN_ok ht h
  have hB := (box_ok ht h hb).oks G
  obtain ⟨reg, φ, hφ, -, pt⟩ := reg_law G
  have hp := Real.pi_pos
  have ghlo := G.lo; have ghl := G.lohi; have ghi := G.hi; have g0 := G.h0; have g1 := G.h1; have g01 := G.h01
  refine ⟨reg, ?_, φ, _, {t | ∃ y ∈ (regN uc uh la lb ld).R, t.1 = unitPt y ∧ t.2 = φ y}, ⟨measurable_id, hφ, ?_⟩, hB, ⟨measurable_unitPt', hφ, ?_⟩, ?_⟩
  · have a := integral_Bin (u₀ := (regN uc uh la lb ld).u₀) (u₁ := (regN uc uh la lb ld).u₁) (lo := (regN uc uh la lb ld).lo) (hi := (regN uc uh la lb ld).hi) g0 g01.le g1 (by linarith) ghl.le (fun _ => 1) measurable_const (C := 1) (by simp)
    rw [intervalIntegral.integral_congr (g := fun _ => (regN uc uh la lb ld).hi - (regN uc uh la lb ld).lo) (fun u hu => by
      rw [Set.uIcc_of_le g01.le] at hu
      beta_reduce
      rw [min_eq_left (full_wid G hu.1 hu.2), max_eq_right ghl.le]; simp)] at a
    simp only [setIntegral_const, smul_eq_mul, mul_one, intervalIntegral.integral_const] at a
    change volume.real (regN uc uh la lb ld).R = _ at a
    rw [a]; simp only [regN]; field_simp; ring
  · filter_upwards [ProbabilityTheory.ae_cond_mem reg.meas] with y hy
    exact pt y hy
  · filter_upwards [ProbabilityTheory.ae_cond_mem reg.meas] with y hy
    exact ⟨y, hy, rfl, rfl⟩
  have dr : ∀ y ∈ (regN uc uh la lb ld).R, 0 ≤ SectorAux.dir y ∧ SectorAux.dir y ≤ Real.pi / 6 ∧ SectorAux.dir y = 2 * Real.pi * uc / NA + 2 * Real.pi * uh / NA * (φ y).1 := fun y hy => by
    obtain ⟨x1, x2, x3⟩ := pt y hy
    have w1 := abs_le.1 x1; have w2 := abs_le.1 x2
    have s0 : 0 < ((regN uc uh la lb ld).lo + (regN uc uh la lb ld).hi) / 2 + ((regN uc uh la lb ld).hi - (regN uc uh la lb ld).lo) / 2 * (φ y).2 := by nlinarith
    obtain ⟨u, hu⟩ : ∃ u, u = ((regN uc uh la lb ld).u₀ + (regN uc uh la lb ld).u₁) / 2 + ((regN uc uh la lb ld).u₁ - (regN uc uh la lb ld).u₀) / 2 * (φ y).1 := ⟨_, rfl⟩
    have u0 : 0 ≤ u := by rw [hu]; nlinarith
    have u1 : u ≤ Real.pi / 6 := by rw [hu]; nlinarith
    have : SectorAux.dir y = u := by
      rw [x3, Reg.pt, ← hu]; exact (SectorAux.dir_circ (Real.sqrt_pos.2 s0) (by linarith) (by linarith)).2
    rw [this]
    refine ⟨u0, u1, ?_⟩
    rw [hu]; simp only [regN]; ring
  simp only [regChk, Bool.and_eq_true, Nat.ble_eq] at h
  have h2 : uh ≤ uc := h.1.1.1.1.1.2
  have h3 : uc + uh ≤ 256 := h.1.1.1.1.2
  have hNA : NA = 3072 := rfl
  obtain ⟨-, -, t3, t4⟩ := ht uc (by omega)
  simp only [unitChk, Bool.and_eq_true, Nat.ble_eq] at hM
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, f⟩, q1⟩, q2⟩, z⟩, th1⟩, th2⟩, hu⟩ := hM
  have q1 := Nat.eq_of_beq_eq_true q1; have q2 := Nat.eq_of_beq_eq_true q2; have z := Nat.eq_of_beq_eq_true z
  generalize entry tab uc = E at c1 c2 hu t3 t4
  generalize bias bM.Yx = X at f z hu
  generalize bias bM.Yy = Y at f z hu
  generalize bias bM.Q = Q at f q1 q2
  generalize (uh *' STEP +' 2048) /' 4096 = th at th1 th2 hu
  have P := unitP_box hu
  have th' : |2 * Real.pi * uh / NA - th / 2 ^ 28| ≤ 3 / 5 / 2 ^ 28 := by
    have w := (Nat.cast_le (α := ℝ)).2 th2
    simp only [mul'] at w
    push_cast [adist_cast] at w
    have w := abs_le.1 w
    have s1 := abs_le.1 step_near
    have r0 : (0 : ℝ) ≤ uh := Nat.cast_nonneg _
    have r3' : (uh : ℝ) ≤ 256 := by exact_mod_cast (by omega : uh ≤ 256)
    obtain ⟨u, hu⟩ : ∃ u, u = 2 * Real.pi / NA := ⟨_, rfl⟩
    rw [← hu] at s1
    rw [show 2 * Real.pi * uh / NA = u * uh by rw [hu]; ring]
    have s2 := mul_le_mul_of_nonneg_left s1.1 r0
    have s3 := mul_le_mul_of_nonneg_left s1.2 r0
    rw [abs_le]; constructor <;> linarith [w.1, w.2]
  simp only [ceA, add', Nat.add_eq_zero_iff] at z
  obtain ⟨⟨⟨⟨⟨⟨x0, x7⟩, x8, x8'⟩, x14⟩, x15, x15'⟩, x16, x16'⟩, ⟨⟨⟨⟨y0, y7⟩, y8, y8'⟩, y14⟩, y15, y15'⟩, y16, y16'⟩ := z
  refine frmE_ok f ?_ ?_
  · rintro η x y ⟨w, hw, h, hx⟩
    have hx1 : x = (φ w).1 := congrArg Prod.fst hx
    have hx2 : y = (φ w).2 := congrArg Prod.snd hx
    clear hx
    subst hx1 hx2
    obtain ⟨x1, x2, -⟩ := pt w hw
    obtain ⟨d0, d1, -⟩ := dr w hw
    change η = unitPt w at h
    rw [h]
    exact ⟨x1, x2, (unitPt_nsq w).ge, by rw [unitPt_nsq]; norm_num, unitPt_hex d0 d1⟩
  · rintro η x y ⟨w, hw, h, hx⟩
    have hx1 : x = (φ w).1 := congrArg Prod.fst hx
    have hx2 : y = (φ w).2 := congrArg Prod.snd hx
    clear hx
    subst hx1 hx2
    obtain ⟨x1, x2, -⟩ := pt w hw
    obtain ⟨-, -, d⟩ := dr w hw
    change η = unitPt w at h
    refine ⟨?_, ?_⟩
    · have K := boxP_ok (q := 1) (α := 2 * Real.pi * uc / NA) x1 x2 P (by norm_num)
        (by rw [mod', sub', Nat.cast_sub (show 268435456 ≤ E % 1073741824 from c1)]; refine le_trans (le_of_eq ?_) t3; norm_num)
        (by rw [div', sub', Nat.cast_sub (show 268435456 ≤ E / 1073741824 from c2)]; refine le_trans (le_of_eq ?_) t4; norm_num) th1 th'
      rw [← d] at K
      refine le_trans (le_of_eq ?_) K
      rw [h]
      simp only [unitPt, circ, eE, rowsE, ev2_cons, ev_cons, ceZ_eq, ev2_nil, ev_nil, x0, x7, x8, x8', x14, x15, x15', x16, x16', y0, y7, y8, y8', y14, y15, y15', y16, y16']
      rw [mul_div_cancel₀ _ (by positivity : (√3 : ℝ) ≠ 0)]
      push_cast; ring
    · rw [one_ok q1 q2, h, unitPt_nsq, Real.sqrt_one, div_self (by norm_num), sub_self, abs_zero]; exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _)
end SigmaFifteen.Num
