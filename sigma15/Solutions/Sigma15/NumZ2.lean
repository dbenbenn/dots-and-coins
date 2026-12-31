import Solutions.Sigma15.NumZ1
/-!
# The integer checker, first cell of distances: points near an edge of the hexagon
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open MeasureTheory SigmaFourteen Pol Arcs

theorem nbI_pts (idx : ℕ) (h : idx ∈ nbI) : (ptL idx).1 ^ 2 + 3 * (ptL idx).2 ^ 2 = 4 := by
  simp only [nbI, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [ptL, ptI, latPt]
/-- the lattice points of length `2` -/
theorem six {i j : ℤ} (h0 : (i, j) ≠ (0, 0)) (h : (2 * i + j) ^ 2 + 3 * j ^ 2 < 12) : ∃ idx ∈ nbI, ptL idx = latPt i j := by
  have hj : -2 < j ∧ j < 2 := by constructor <;> nlinarith [sq_nonneg (2 * i + j)]
  have hi : -4 < 2 * i + j ∧ 2 * i + j < 4 := by constructor <;> nlinarith [sq_nonneg j]
  have hi' : -3 < i ∧ i < 3 := by omega
  obtain ⟨j1, j2⟩ := hj; obtain ⟨i1, i2⟩ := hi'
  have key : ∀ i' : ℤ, ∀ j' : ℤ, ∀ idx ∈ nbI, ptI idx = (i', j') → i = i' → j = j' → ∃ idx ∈ nbI, ptL idx = latPt i j := fun i' j' idx hi e e1 e2 => ⟨idx, hi, by unfold ptL; rw [e, e1, e2]⟩
  interval_cases j <;> interval_cases i <;> first
    | exact absurd rfl h0
    | (exfalso; norm_num at h; done)
    | exact key 1 0 8257 (by decide) (by decide) rfl rfl
    | exact key (-1) 0 8255 (by decide) (by decide) rfl rfl
    | exact key 0 1 8384 (by decide) (by decide) rfl rfl
    | exact key 0 (-1) 8128 (by decide) (by decide) rfl rfl
    | exact key (-1) 1 8383 (by decide) (by decide) rfl rfl
    | exact key 1 (-1) 8129 (by decide) (by decide) rfl rfl

/-- **Only points near an edge have arcs of neighbors.** -/
theorem near_of_arc {C : Cell} (h1 : C.r1 ≤ 1 / 16) {r α : ℝ} (hr : 0 < r) (hr1 : r ≤ C.r1) {y : PQ} (hy : nsq y < 4 / 3) {l : ℤ × ℤ} (hl : l ≠ (0, 0))
    (h : nsq (circ r α + latPt l.1 l.2 - y) ≤ nsq y) : Near C y := by
  obtain ⟨i, j⟩ := l
  obtain ⟨u, hu⟩ : ∃ u : PQ, u = latPt i j := ⟨_, rfl⟩
  dsimp only at h; rw [← hu] at h
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have G : GG r α u y ≤ 0 := by unfold GG; linarith
  rw [GG_eq] at G; unfold gg at G
  set c := Real.cos α; set s := Real.sin α
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq α
  -- `L ≤ 2 r |u - y|`
  obtain ⟨N, hN⟩ : ∃ N, N = u.1 ^ 2 + (√3 * u.2) ^ 2 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = u.1 * y.1 + √3 * u.2 * (√3 * y.2) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = y.1 ^ 2 + (√3 * y.2) ^ 2 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = c * (u.1 - y.1) + s * (√3 * u.2 - √3 * y.2) := ⟨_, rfl⟩
  have q0 : 0 ≤ q := by rw [hq]; positivity
  have q1 : q < 4 / 3 := by rw [hq, mul_pow, h3]; exact hy
  have t2 : t ^ 2 ≤ N - 2 * D + q := by
    have e : N - 2 * D + q = (u.1 - y.1) ^ 2 + (√3 * u.2 - √3 * y.2) ^ 2 := by rw [hN, hD, hq]; ring
    rw [e, ht]
    have : (c * (u.1 - y.1) + s * (√3 * u.2 - √3 * y.2)) ^ 2 + (c * (√3 * u.2 - √3 * y.2) - s * (u.1 - y.1)) ^ 2 = (c ^ 2 + s ^ 2) * ((u.1 - y.1) ^ 2 + (√3 * u.2 - √3 * y.2) ^ 2) := by ring
    rw [hcs, one_mul] at this
    linarith [sq_nonneg (c * (√3 * u.2 - √3 * y.2) - s * (u.1 - y.1))]
  have G' : r ^ 2 + (N - 2 * D) + 2 * r * t ≤ 0 := by rw [hN, hD, ht]; linarith
  have D2 : D ^ 2 ≤ N * q := by
    have : N * q - D ^ 2 = (u.1 * (√3 * y.2) - √3 * u.2 * y.1) ^ 2 := by rw [hN, hD, hq]; ring
    linarith [sq_nonneg (u.1 * (√3 * y.2) - √3 * u.2 * y.1)]
  obtain ⟨L, hL⟩ : ∃ L, L = N - 2 * D := ⟨_, rfl⟩
  rw [← hL] at t2 G'
  have r16 : r ≤ 1 / 16 := hr1.trans h1
  have L1 : L ≤ 2.7 * r := by
    by_contra hc; push Not at hc
    have a1 : L ≤ -(2 * r * t) := by nlinarith
    have L0 : 0 < L := by linarith [mul_pos (by norm_num : (0 : ℝ) < 2.7) hr]
    have a2 : L ^ 2 ≤ (2 * r) ^ 2 * (L + q) := by
      calc L ^ 2 ≤ (-(2 * r * t)) ^ 2 := pow_le_pow_left₀ L0.le a1 2
        _ = (2 * r) ^ 2 * t ^ 2 := by ring
        _ ≤ _ := by gcongr
    have a3 : 2.45 * r ≤ L - 4 * r ^ 2 := by nlinarith
    have a4 : (2.7 * r) * (2.45 * r) ≤ L * (L - 4 * r ^ 2) := mul_le_mul hc.le a3 (by positivity) L0.le
    have a5 : (2 * r) ^ 2 * q ≤ (2 * r) ^ 2 * (4 / 3) := by gcongr
    nlinarith [mul_pos hr hr]
  have N0 : 0 ≤ N := by rw [hN]; positivity
  have N12 : N < 12 := by
    by_contra hc; push Not at hc
    have a1 : N - 0.17 ≤ 2 * D := by linarith
    have a2 : (N - 0.17) ^ 2 ≤ (2 * D) ^ 2 := pow_le_pow_left₀ (by linarith) a1 2
    have a3 : N * q ≤ N * (4 / 3) := by gcongr
    nlinarith
  have hNz : N = (((2 * i + j) ^ 2 + 3 * j ^ 2 : ℤ) : ℝ) := by rw [hN, hu, mul_pow, h3]; simp only [latPt]; push_cast; ring
  obtain ⟨idx, hi, e⟩ := six hl (by rw [hNz] at N12; exact_mod_cast N12)
  have N4 : N = 4 := by rw [← nbI_pts idx hi, e, ← hu, hN, mul_pow, h3]
  refine ⟨idx, hi, ?_⟩
  rw [e, ← hu]
  have : D = u.1 * y.1 + 3 * u.2 * y.2 := by rw [hD]; linear_combination u.2 * y.2 * h3
  rw [← this, ← N4]
  linarith

/-! ### From the box -/
section
variable {a : ℕ} {P : Pol} (h : Rq a P) (hP : P.n1 < 2 ^ 157)
include h hP
theorem coZ_eq : coZ (bias a) 0 = P.b ∧ coZ (bias a) 7 = P.x ∧ coZ (bias a) 8 = P.y ∧ coZ (bias a) 14 = P.xx ∧ coZ (bias a) 15 = P.xy ∧ coZ (bias a) 16 = P.yy := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, -⟩ := P.le_n1
  have k : ∀ k < 21, ∀ c, cof (fun c => (min c (2 ^ 157) + 2 ^ 158).toNat) P k = (min c (2 ^ 157) + 2 ^ 158).toNat → |c| ≤ P.n1 → coZ (bias a) k = c := fun k hk c e hc => by
    unfold coZ; rw [lane_eq h hP k hk, e, lane_cast hP _ hc]; ring
  exact ⟨k 0 (by norm_num) _ rfl h0, k 7 (by norm_num) _ rfl h1, k 8 (by norm_num) _ rfl h2, k 14 (by norm_num) _ rfl h4, k 15 (by norm_num) _ rfl h5, k 16 (by norm_num) _ rfl h6⟩
end

theorem farT_sound {L m : ℕ} {c cx cy cxx cxy cyy σ : ℤ} (h : farT L c cx cy cxx cxy cyy σ m = true) (hσ : σ = 1 ∨ σ = -1) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hf : c + cx * x + cy * y + cxx * x ^ 2 + cxy * (x * y) + cyy * y ^ 2 ≤ L) : 1 + σ * x ≤ m / 2 ^ 19 := by
  obtain ⟨A, hA⟩ : ∃ A, A = c - σ * cx + cxx - |cy - σ * cxy| - |cyy| := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = σ * cx - 2 * cxx - |cxy| := ⟨_, rfl⟩
  have h' : (L : ℤ) * 2 ^ 38 < A * 2 ^ 38 + B * m * 2 ^ 19 + cxx * m ^ 2 ∧ ((cxx ≤ 0 ∧ (L : ℤ) < A + 2 * B + 4 * cxx) ∨ (0 ≤ cxx ∧ 0 ≤ B * 2 ^ 19 + 2 * cxx * m)) := by
    rw [hA, hB]; simpa [farT] using h
  clear h
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 1 + σ * x := ⟨_, rfl⟩
  have s2 : (σ : ℝ) * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have sx : |(σ : ℝ) * x| ≤ 1 := by rcases hσ with rfl | rfl <;> simpa using hx
  have xw : x = σ * (w - 1) := by rw [hw]; linear_combination -x * s2
  have x1 := abs_le.1 sx
  have w0 : 0 ≤ w := by rw [hw]; linarith
  have w2 : w ≤ 2 := by rw [hw]; linarith
  have low : (A : ℝ) + B * w + cxx * w ^ 2 ≤ L := by
    refine le_trans ?_ hf
    have y2 : y ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hy
    have a1 : |((cy : ℝ) - σ * cxy) * y| ≤ |(cy : ℝ) - σ * cxy| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hy
    have a2 : |(cyy : ℝ) * y ^ 2| ≤ |(cyy : ℝ)| := by rw [abs_mul, abs_of_nonneg (sq_nonneg y)]; exact mul_le_of_le_one_right (abs_nonneg _) y2
    have a3 : |(σ * cxy : ℝ) * y| ≤ |(cxy : ℝ)| := by
      have : |(σ : ℝ)| = 1 := by rcases hσ with rfl | rfl <;> norm_num
      rw [abs_mul, abs_mul, this, one_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hy
    have a4 := mul_le_mul_of_nonneg_right (abs_le.1 a3).1 w0
    have e : (c : ℝ) + cx * x + cy * y + cxx * x ^ 2 + cxy * (x * y) + cyy * y ^ 2 =
        (c - σ * cx + cxx) + (σ * cx - 2 * cxx) * w + cxx * w ^ 2 + (cy - σ * cxy) * y + (σ * cxy) * y * w + cyy * y ^ 2 := by
      rw [xw]; linear_combination (cxx * (w - 1) ^ 2 : ℝ) * s2
    rw [e, hA, hB]; push_cast
    linarith [(abs_le.1 a1).1, (abs_le.1 a2).1]
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = m / 2 ^ 19 := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by rw [hM]; positivity
  have at0 : (L : ℝ) < A + B * M + cxx * M ^ 2 := by
    have : (L : ℝ) * 2 ^ 38 < A * 2 ^ 38 + B * m * 2 ^ 19 + cxx * m ^ 2 := by exact_mod_cast h'.1
    have e : (A : ℝ) + B * M + cxx * M ^ 2 = (A * 2 ^ 38 + B * m * 2 ^ 19 + cxx * m ^ 2) / 2 ^ 38 := by rw [hM]; field_simp
    rw [e, lt_div_iff₀ (by norm_num)]; exact this
  rw [← hw, ← hM]
  by_contra hc; push Not at hc
  rcases h'.2 with ⟨d, e⟩ | ⟨d, e⟩
  · have d : (cxx : ℝ) ≤ 0 := by exact_mod_cast d
    have e : (L : ℝ) < A + 2 * B + 4 * cxx := by exact_mod_cast e
    -- concave: above the chord from `M` to `2`
    have a1 := mul_pos (sub_pos.2 hc) (sub_pos.2 e)
    rcases eq_or_lt_of_le w2 with h2 | h2
    · rw [h2] at low; linarith
    have a2 := mul_pos (sub_pos.2 h2) (sub_pos.2 at0)
    have a3 := mul_nonneg (mul_nonneg (neg_nonneg.2 d) (mul_nonneg (sub_nonneg.2 hc.le) (sub_nonneg.2 w2))) (sub_nonneg.2 (hc.le.trans w2))
    have a4 := mul_nonneg (sub_nonneg.2 (hc.le.trans w2)) (sub_nonneg.2 low)
    linarith [show (w - M) * (A + 2 * B + 4 * cxx - L) + (2 - w) * (A + B * M + cxx * M ^ 2 - L) + -(cxx : ℝ) * ((w - M) * (2 - w)) * (2 - M) + (2 - M) * (L - (A + B * w + cxx * w ^ 2)) = 0 by ring]
  · have d : (0 : ℝ) ≤ cxx := by exact_mod_cast d
    have e : (0 : ℝ) ≤ B * 2 ^ 19 + 2 * cxx * m := by exact_mod_cast e
    have e' : (0 : ℝ) ≤ B + 2 * cxx * M := by
      have : (B : ℝ) + 2 * cxx * M = (B * 2 ^ 19 + 2 * cxx * m) / 2 ^ 19 := by rw [hM]; field_simp
      rw [this]; positivity
    have a1 := mul_nonneg (sub_nonneg.2 hc.le) e'
    have a2 := mul_nonneg d (sq_nonneg (w - M))
    linarith [show (w - M) * (B + 2 * cxx * M) + cxx * (w - M) ^ 2 = (A + B * w + cxx * w ^ 2) - (A + B * M + cxx * M ^ 2) by ring]

theorem u1_strip {σ t : ℝ} (hσ : σ = 1 ∨ σ = -1) (ht : 0 ≤ t) : Rule.u1.real {x | 1 + σ * x ≤ t} ≤ t / 2 := by
  have h1 : Set.Icc (-1 : ℝ) 1 ∩ {x | 1 + σ * x ≤ t} ⊆ if σ = 1 then Set.Icc (-1) (t - 1) else Set.Icc (1 - t) 1 := by
    rintro x ⟨⟨a, b⟩, c⟩
    simp only [Set.mem_ofPred_eq] at c
    rcases hσ with rfl | rfl
    · rw [if_pos rfl]; exact ⟨a, by linarith⟩
    · rw [if_neg (by norm_num)]; exact ⟨by linarith, b⟩
  have h2 : volume.real (Set.Icc (-1 : ℝ) 1 ∩ {x | 1 + σ * x ≤ t}) ≤ t := by
    refine (measureReal_mono h1 (by split_ifs <;> simp)).trans (le_of_eq ?_)
    split_ifs <;> simp [measureReal_def, ht]
  unfold Rule.u1
  rw [measureReal_def, ProbabilityTheory.cond_apply measurableSet_Icc, ENNReal.toReal_mul, ← measureReal_def, Real.volume_Icc, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by norm_num)]
  norm_num; linarith

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {φ : Ω → ℝ × ℝ}
omit [IsProbabilityMeasure μ] in
/-- a strip along a side of the box -/
theorem U_strip (hφ : MeasurePreserving φ μ Rule.U) {σ t : ℝ} (hσ : σ = 1 ∨ σ = -1) (ht : 0 ≤ t) :
    μ.real {ω | 1 + σ * (φ ω).1 ≤ t} ≤ t / 2 ∧ μ.real {ω | 1 + σ * (φ ω).2 ≤ t} ≤ t / 2 := by
  have m1 : MeasurableSet {x : ℝ | 1 + σ * x ≤ t} := measurableSet_le (by fun_prop) measurable_const
  have p1 : MeasurePreserving (fun ω => (φ ω).1) μ Rule.u1 := (measurePreserving_fst (μ := Rule.u1) (ν := Rule.u1)).comp hφ
  have p2 : MeasurePreserving (fun ω => (φ ω).2) μ Rule.u1 := (measurePreserving_snd (μ := Rule.u1) (ν := Rule.u1)).comp hφ
  have e1 := p1.measure_preimage m1.nullMeasurableSet
  have e2 := p2.measure_preimage m1.nullMeasurableSet
  constructor
  · rw [measureReal_def, show μ {ω | 1 + σ * (φ ω).1 ≤ t} = _ from e1]; exact u1_strip hσ ht
  · rw [measureReal_def, show μ {ω | 1 + σ * (φ ω).2 ≤ t} = _ from e2]; exact u1_strip hσ ht

theorem ann6 : ∀ idx ∈ nbI, annIn C1 idx = true ∧ idx < 16384 := by decide +kernel
theorem gL_rep {b : Box} {idx : ℕ} {Px Py : Pol} {X J : ℤ} (hx : Rep b.Yx Px) (hy : Rep b.Yy Py) (hX : Rep (ptX idx) (cst X)) (hJ : Rep (ptJ idx) (cst J)) :
    Rq (gL b idx) (((cst (ptN idx)).smul (2 ^ 56)).add (-(((((cst X).mul Px).add ((cst J).mul Py)).smul (2 ^ 1))))) :=
  (((Rq.cst _).shl 56).add ((((hX.q.mul hx.q).add (hJ.q.mul hy.q)).shl 1).mod.neg)).mod.q

theorem gL_val {b : Box} {C D : Cell} {idx : ℕ} {η : PQ} {x y : ℝ} {Px Py Pq : Pol} {rc rho : ℕ} {i j : ℤ} (H : Ctx b D idx η x y Px Py Pq rc rho i j) (hi : idx ∈ nbI) {L : ℕ}
    (hκ : 4 - 2 * ((ptL idx).1 * η.1 + 3 * (ptL idx).2 * η.2) ≤ 2.7 * C.r1) (hL : L = ((27 *' C.rp) /' 10 +' 4 *' b.eY +' 5) <<' 28) :
    (((cst (ptN idx)).smul (2 ^ 56)).add (-(((((cst ((2 * i + j) * 2 ^ 28)).mul Px).add ((cst (j * S3)).mul Py)).smul (2 ^ 1))))).ev x y 0 ≤ L := by
  have h3 := sq3
  have N4 : (ptN idx : ℤ) = 4 := by
    have := nbI_pts idx hi; rw [H.l] at this; dsimp only at this; rw [H.N]; exact_mod_cast this
  have l4 : (2 * (i : ℝ) + j) ^ 2 + (√3 * j) ^ 2 = 2 ^ 2 := by have := nbI_pts idx hi; rw [H.l] at this; dsimp only at this; rw [mul_pow, h3]; linarith
  have j1 : |(j : ℝ)| ≤ 1.2 := abs_le_of_sq_le_sq (by rw [mul_pow, h3] at l4; norm_num; linarith [sq_nonneg (2 * (i : ℝ) + j), sq_nonneg (j : ℝ)]) (by norm_num)
  have e0 := nonneg_e b
  have p1 := cs2 (M := 2) (N := (b.eY : ℝ) / 2 ^ 28) (by norm_num) e0 l4.le (H.ptY 0)
  have p2 : |Py.ev x y 0 / 2 ^ 28| ≤ 1.22 := abs_le_of_sq_le_sq (by have := H.nY 0; linarith [sq_nonneg (Px.ev x y 0 / 2 ^ 28)]) (by norm_num)
  have p3 : |(((j * S3 : ℤ) : ℝ) / 2 ^ 28 - √3 * j) * (Py.ev x y 0 / 2 ^ 28)| ≤ |(j : ℝ)| * (1 / 2 ^ 28) * 1.22 := by
    rw [abs_mul]; exact mul_le_mul Ctx.J2 p2 (abs_nonneg _) (mul_nonneg (abs_nonneg _) (by norm_num))
  have p4 : |(j : ℝ)| * (1 / 2 ^ 28) * 1.22 ≤ 1.2 * (1 / 2 ^ 28) * 1.22 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right j1 (by norm_num)) (by norm_num)
  rw [H.l] at hκ
  dsimp only at hκ
  have fl : 27 * (C.rp : ℝ) / 10 ≤ (((27 *' C.rp) /' 10 : ℕ) : ℝ) + 1 := by
    have := Nat.lt_div_mul_add (a := 27 * C.rp) (b := 10) (by norm_num)
    have : ((27 * C.rp : ℕ) : ℝ) ≤ (((27 * C.rp) / 10 * 10 + 10 : ℕ) : ℝ) := by exact_mod_cast this.le
    simp only [mul', div']; push_cast at this; linarith
  have eL : (L : ℝ) = 2 ^ 28 * ((((27 *' C.rp) /' 10 : ℕ) : ℝ) + 4 * b.eY + 5) := by rw [hL, shl']; simp only [add', mul']; push_cast; ring
  rw [eL, cst_mul, cst_mul, ev_add, ev_smul, ev_neg, ev_smul, ev_add, ev_smul, ev_smul, ev_cst, N4]
  unfold Cell.r1 at hκ
  generalize (((27 *' C.rp) /' 10 : ℕ) : ℝ) = fr at *
  have e1 : ((((2 * i + j) * 2 ^ 28 : ℤ)) : ℝ) = 2 ^ 28 * (2 * i + j) := by push_cast; ring
  rw [e1]
  obtain ⟨X, hX⟩ : ∃ X, X = Px.ev x y 0 / 2 ^ 28 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Py.ev x y 0 / 2 ^ 28 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = ((j * S3 : ℤ) : ℝ) / 2 ^ 28 := ⟨_, rfl⟩
  have eX : Px.ev x y 0 = 2 ^ 28 * X := by rw [hX]; ring
  have eY : Py.ev x y 0 = 2 ^ 28 * Y := by rw [hY]; ring
  have eT : ((j * S3 : ℤ) : ℝ) = 2 ^ 28 * T := by rw [hT]; ring
  rw [← hX, ← hY] at p1; rw [← hY, ← hT] at p3; rw [eX, eY, eT]
  have a1 := abs_le.1 p1; have a3 := abs_le.1 p3
  have k : 4 - 2 * ((2 * (i : ℝ) + j) * X + T * Y) ≤ 2.7 * (C.rp / 2 ^ 28) + 2 * (2 * (b.eY / 2 ^ 28)) + 2 * (1.2 * (1 / 2 ^ 28) * 1.22) := by
    have e : 4 - 2 * ((2 * (i : ℝ) + j) * X + T * Y) = (4 - 2 * ((2 * (i : ℝ) + j) * η.1 + 3 * j * η.2)) + 2 * ((2 * (i : ℝ) + j) * (η.1 - X) + √3 * j * (√3 * η.2 - Y)) - 2 * ((T - √3 * j) * Y) := by
      linear_combination (-2 * j * η.2 : ℝ) * h3
    rw [e]; linarith
  have k' := mul_le_mul_of_nonneg_left k (by norm_num : (0 : ℝ) ≤ 2 ^ 56)
  norm_num at k' fl ⊢
  linarith

attribute [local irreducible] C1 in
theorem nbOK_sound {b : Box} {C : Cell} {S : Set (PQ × ℝ × ℝ)} (hb : b.OKS S) {idx h : ℕ} (hi : idx ∈ nbI) (hk : nbOK b C idx h = true) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ (1 ≤ ((h / 4 : ℕ) : ℝ) / 2 ^ 20 ∨
      (∀ η x y, (η, x, y) ∈ S → 4 - 2 * ((ptL idx).1 * η.1 + 3 * (ptL idx).2 * η.2) ≤ 2.7 * C.r1 → 1 + σ * x ≤ ((h / 4 : ℕ) : ℝ) / 2 ^ 19) ∨
      (∀ η x y, (η, x, y) ∈ S → 4 - 2 * ((ptL idx).1 * η.1 + 3 * (ptL idx).2 * η.2) ≤ 2.7 * C.r1 → 1 + σ * y ≤ ((h / 4 : ℕ) : ℝ) / 2 ^ 19)) := by
  obtain ⟨s, hs⟩ : ∃ s : ℤ, s = cond (Nat.beq ((h /' 2) %' 2) 0) 1 (-1) := ⟨_, rfl⟩
  have s1 : s = 1 ∨ s = -1 := by rw [hs]; cases Nat.beq ((h /' 2) %' 2) 0 <;> simp
  refine ⟨s, by rcases s1 with rfl | rfl <;> simp, ?_⟩
  obtain ⟨L, hL⟩ : ∃ L, L = ((27 *' C.rp) /' 10 +' 4 *' b.eY +' 5) <<' 28 := ⟨_, rfl⟩
  have hk' : (Nat.ble 1048576 (h /' 4) || cond (Nat.beq (h %' 2) 0) (farT L (coZ (bias (gL b idx)) 0) (coZ (bias (gL b idx)) 7) (coZ (bias (gL b idx)) 8) (coZ (bias (gL b idx)) 14) (coZ (bias (gL b idx)) 15) (coZ (bias (gL b idx)) 16) s (h /' 4))
      (farT L (coZ (bias (gL b idx)) 0) (coZ (bias (gL b idx)) 8) (coZ (bias (gL b idx)) 7) (coZ (bias (gL b idx)) 16) (coZ (bias (gL b idx)) 15) (coZ (bias (gL b idx)) 14) s (h /' 4))) = true := by
    rw [hL, hs]; exact hk
  clear hk
  rw [Bool.or_eq_true] at hk'
  rcases hk' with hk | hk
  · left; have := Nat.le_of_ble_eq_true hk
    rw [le_div_iff₀ (by norm_num)]; exact_mod_cast (by simpa using this : 1048576 ≤ h / 4)
  right
  obtain ⟨Px, Py, Pq, rc, rho, i, j, HH⟩ := ctx (idx := idx) hb.pol hb.small (fun η x y h => ⟨(hb.pts η x y h).1, (hb.pts η x y h).2.1, (hb.pts η x y h).2.2.2.1.le⟩) C1_OK (ann6 idx hi).2 (ann6 idx hi).1
  by_cases hS : S.Nonempty
  swap
  · left; intro η x y h; exact absurd ⟨_, h⟩ hS
  have hP : ∃ P : Pol, P.n1 < 2 ^ 157 ∧ Rq (gL b idx) P ∧ ∀ η x y, (η, x, y) ∈ S → 4 - 2 * ((ptL idx).1 * η.1 + 3 * (ptL idx).2 * η.2) ≤ 2.7 * C.r1 → P.ev x y 0 ≤ L := by
    refine ⟨_, ?_, by obtain ⟨⟨η, x, y⟩, h⟩ := hS; exact gL_rep (HH η x y h).Yx (HH η x y h).Yy (HH η x y h).X (HH η x y h).J, ?_⟩
    · obtain ⟨⟨η, x, y⟩, h⟩ := hS
      obtain ⟨-, h2, h3, h4, h5, h6⟩ := (HH η x y h).size
      have hx0 := n1_nonneg Px; have hy0 := n1_nonneg Py
      have a1 := n1_add ((cst (ptN idx)).smul (2 ^ 56)) (-(((((cst ((2 * i + j) * 2 ^ 28)).mul Px).add ((cst (j * S3)).mul Py)).smul (2 ^ 1))))
      have a2 := n1_add (Px.smul ((2 * i + j) * 2 ^ 28)) (Py.smul (j * S3))
      have b1 := mul_le_mul h2 h4 hx0 (by norm_num); have b2 := mul_le_mul h3 h5 hy0 (by norm_num)
      rw [n1_smul, n1_smul] at a2
      rw [n1_neg, n1_smul, n1_smul, n1_cst, cst_mul, cst_mul, Nat.abs_cast] at a1
      rw [cst_mul, cst_mul]
      refine a1.trans_lt ?_
      norm_num at a2 b1 b2 ⊢
      linarith
    · intro η x y h hκ
      have H := HH η x y h
      exact gL_val H hi hκ hL
  obtain ⟨P, nP, rP, vP⟩ := hP
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := coZ_eq rP nP
  rw [c1, c2, c3, c4, c5, c6, div'] at hk
  have ev0 : ∀ x y : ℝ, P.ev x y 0 = P.b + P.x * x + P.y * y + P.xx * x ^ 2 + P.xy * (x * y) + P.yy * y ^ 2 := fun x y => by unfold ev; ring
  cases hq : Nat.beq (h %' 2) 0
  · rw [hq, cond_false] at hk
    right; intro η x y h hκ
    refine farT_sound hk s1 (hb.pts η x y h).2.1 (hb.pts η x y h).1 (le_trans (le_of_eq ?_) (vP η x y h hκ))
    rw [ev0]; ring
  · rw [hq, cond_true] at hk
    left; intro η x y h hκ
    refine farT_sound hk s1 (hb.pts η x y h).1 (hb.pts η x y h).2.1 (le_trans (le_of_eq ?_) (vP η x y h hκ))
    rw [ev0]

theorem nearOK_sound {b : Box} {C : Cell} {S : Set (PQ × ℝ × ℝ)} {E : Ω → PQ} {H m : ℕ} (hb : b.OKS S) (hL : Law μ S E φ) (h : nearOK b C H m = true) :
    μ.real {ω | Near C (E ω)} ≤ m / 2 ^ 20 := by
  simp only [nearOK, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h1, h2⟩ := h
  have one : ∀ idx ∈ nbI, ∀ g, nbOK b C idx g = true → μ.real {ω | 4 - 2 * ((ptL idx).1 * (E ω).1 + 3 * (ptL idx).2 * (E ω).2) ≤ 2.7 * C.r1} ≤ ((g / 4 : ℕ) : ℝ) / 2 ^ 20 := by
    intro idx hi g hg
    obtain ⟨σ, s1, h⟩ := nbOK_sound hb hi hg
    have t0 : (0 : ℝ) ≤ ((g / 4 : ℕ) : ℝ) / 2 ^ 19 := by positivity
    have ee : ((g / 4 : ℕ) : ℝ) / 2 ^ 19 / 2 = ((g / 4 : ℕ) : ℝ) / 2 ^ 20 := by ring
    have st := U_strip hL.law s1 t0
    rw [ee] at st
    rcases h with h | h | h
    · exact measureReal_le_one.trans h
    · refine le_trans ?_ st.1
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (hL.mem.mono fun ω hω hκ => h _ _ _ hω hκ))
    · refine le_trans ?_ st.2
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (hL.mem.mono fun ω hω hκ => h _ _ _ hω hκ))
  simp only [nbI, nbsOK, Bool.and_eq_true, and_true] at h1
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := h1
  have b0 := one 8257 (by decide) _ a0; have b1 := one 8255 (by decide) _ a1; have b2 := one 8384 (by decide) _ a2
  have b3 := one 8128 (by decide) _ a3; have b4 := one 8383 (by decide) _ a4; have b5 := one 8129 (by decide) _ a5
  set A : ℕ → Set Ω := fun idx => {ω | 4 - 2 * ((ptL idx).1 * (E ω).1 + 3 * (ptL idx).2 * (E ω).2) ≤ 2.7 * C.r1} with hA
  have sub : {ω | Near C (E ω)} ⊆ A 8257 ∪ (A 8255 ∪ (A 8384 ∪ (A 8128 ∪ (A 8383 ∪ A 8129)))) := by
    rintro ω ⟨idx, hi, hκ⟩
    simp only [nbI, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [hA, Set.mem_union, Set.mem_ofPred_eq, hκ, true_or, or_true]
  have u := measureReal_mono (μ := μ) sub
  have u0 := measureReal_union_le (μ := μ) (A 8257) (A 8255 ∪ (A 8384 ∪ (A 8128 ∪ (A 8383 ∪ A 8129))))
  have u1 := measureReal_union_le (μ := μ) (A 8255) (A 8384 ∪ (A 8128 ∪ (A 8383 ∪ A 8129)))
  have u2 := measureReal_union_le (μ := μ) (A 8384) (A 8128 ∪ (A 8383 ∪ A 8129))
  have u3 := measureReal_union_le (μ := μ) (A 8128) (A 8383 ∪ A 8129)
  have u4 := measureReal_union_le (μ := μ) (A 8383) (A 8129)
  have e : nbSum H 6 = rf H (24 *' 0) 24 / 4 + rf H (24 *' (0 +' 1)) 24 / 4 + rf H (24 *' (0 +' 1 +' 1)) 24 / 4 + rf H (24 *' (0 +' 1 +' 1 +' 1)) 24 / 4 +
      rf H (24 *' (0 +' 1 +' 1 +' 1 +' 1)) 24 / 4 + rf H (24 *' (0 +' 1 +' 1 +' 1 +' 1 +' 1)) 24 / 4 := by
    simp only [nbSum, add', div', mul', zero_add]
  have tot : ((nbSum H 6 : ℕ) : ℝ) ≤ m := by exact_mod_cast h2
  rw [e, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add] at tot
  change μ.real (A 8257) ≤ _ at b0; change μ.real (A 8255) ≤ _ at b1; change μ.real (A 8384) ≤ _ at b2
  change μ.real (A 8128) ≤ _ at b3; change μ.real (A 8383) ≤ _ at b4; change μ.real (A 8129) ≤ _ at b5
  have key := div_le_div_of_nonneg_right tot (by norm_num : (0 : ℝ) ≤ 2 ^ 20)
  refine le_trans ?_ key
  rw [add_div, add_div, add_div, add_div, add_div]
  linarith
end

/-! ### From the area -/
theorem tan_sub_le {a b : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) (h1 : b ≤ Real.pi / 6) : Real.tan b - Real.tan a ≤ 4 / 3 * (b - a) := by
  have hp := Real.pi_pos
  have c : ∀ u, 0 ≤ u → u ≤ Real.pi / 6 → √3 / 2 ≤ Real.cos u := fun u hu hu' => by
    rw [← Real.cos_pi_div_six]; exact Real.cos_le_cos_of_nonneg_of_le_pi hu (by linarith) hu'
  have ca := c a h0 (hab.trans h1); have cb := c b (h0.trans hab) h1
  have s0 : (0 : ℝ) < √3 := by positivity
  have pa : 0 < Real.cos a := by linarith
  have pb : 0 < Real.cos b := by linarith
  have e : Real.tan b - Real.tan a = Real.sin (b - a) / (Real.cos b * Real.cos a) := by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.sin_sub]; field_simp
  have k : 3 / 4 ≤ Real.cos b * Real.cos a := by
    have := mul_le_mul cb ca (by positivity) pb.le
    linarith [sq3, show √3 / 2 * (√3 / 2) = √3 ^ 2 / 4 by ring]
  rw [e, div_le_iff₀ (by linarith)]
  have := Real.sin_le (sub_nonneg.2 hab)
  nlinarith [mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 k)]

theorem strip_vol {δ a b : ℝ} (hab : a ≤ b) : volume {y : PQ | y.1 ∈ Set.Icc (1 - δ) 1 ∧ y.2 ∈ Set.Icc (y.1 * a) (y.1 * b)} ≤ ENNReal.ofReal (δ * (b - a)) := by
  set T : Set PQ := {y : PQ | y.1 ∈ Set.Icc (1 - δ) 1 ∧ y.2 ∈ Set.Icc (y.1 * a) (y.1 * b)} with hT
  have mT : MeasurableSet T := (measurable_fst measurableSet_Icc).inter ((measurableSet_le (by fun_prop) measurable_snd).inter (measurableSet_le measurable_snd (by fun_prop)))
  · rw [Measure.volume_eq_prod, Measure.prod_apply mT]
    calc _ ≤ ∫⁻ x, (Set.Icc (1 - δ) 1).indicator (fun _ => ENNReal.ofReal (b - a)) x := by
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ Set.Icc (1 - δ) 1
          · rw [Set.indicator_of_mem hx]
            have : Prod.mk x ⁻¹' T = Set.Icc (x * a) (x * b) := by ext z; simp only [hT, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Icc]; exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
            rw [this, Real.volume_Icc]
            exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg (sub_nonneg.2 hx.2) (sub_nonneg.2 hab)])
          · rw [Set.indicator_of_notMem hx]
            have : Prod.mk x ⁻¹' T = ∅ := by ext z; simp only [hT, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; exact fun h => hx h.1
            rw [this, measure_empty]
      _ = _ := by
          rw [lintegral_indicator measurableSet_Icc, lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, ← ENNReal.ofReal_mul (sub_nonneg.2 hab)]
          congr 1; ring

/-- a point of the sector near any edge is near the edge `x₁ = 1` -/
theorem near_sector {C : Cell} {y : PQ} (h1 : 0 ≤ y.2) (h2 : 3 * y.2 ≤ y.1) (h : Near C y) : 1 - 0.675 * C.r1 ≤ y.1 := by
  obtain ⟨idx, hi, h⟩ := h
  have : (ptL idx).1 * y.1 + 3 * (ptL idx).2 * y.2 ≤ 2 * y.1 := by
    simp only [nbI, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [ptL, ptI, latPt] <;> linarith
  linarith

theorem stripOK_sound {R : Set PQ} (hR : Region R) {C : Cell} {u₀ u₁ lo hi : ℝ} {uh v0 m : ℕ} (hd : R ⊆ Bin u₀ u₁ lo hi) (h0 : 0 ≤ u₀) (h01 : u₀ ≤ u₁)
    (hu : u₁ ≤ Real.pi / 6) (hw : u₁ - u₀ ≤ 2 * (2 * Real.pi * uh / NA)) (hv : (v0 : ℝ) ≤ 2 ^ 40 * √3 * volume.real R) (hv0 : 0 < v0)
    (h : stripOK C uh v0 m = true) : (nu R).real {y | Near C y} ≤ m / 2 ^ 20 := by
  have s3 := sq3
  have s0 : (0 : ℝ) < √3 := by positivity
  have hr1 : 0 ≤ C.r1 := by unfold Cell.r1; positivity
  have hp := Real.pi_pos
  have t0 : 0 ≤ Real.tan u₀ := Real.tan_nonneg_of_nonneg_of_le_pi_div_two h0 (by linarith)
  have sub : R ∩ {y | Near C y} ⊆ {y : PQ | y.1 ∈ Set.Icc (1 - 0.675 * C.r1) 1 ∧ y.2 ∈ Set.Icc (y.1 * (Real.tan u₀ / √3)) (y.1 * (Real.tan u₁ / √3))} := by
    rintro y ⟨hy, hn⟩
    obtain ⟨hh, -, -, u, ⟨a1, a2⟩, e⟩ := hd hy
    have q0 : 0 < √(nsq y) := Real.sqrt_pos.2 (by linarith [hR.lo y hy])
    have c0 : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have e1 : y.1 = √(nsq y) * Real.cos u := (congrArg Prod.fst e).trans rfl
    have e2 : y.2 = y.1 * (Real.tan u / √3) := by
      have : y.2 = √(nsq y) * Real.sin u / √3 := (congrArg Prod.snd e).trans rfl
      rw [this, e1, Real.tan_eq_sin_div_cos]; field_simp
    have y0 : 0 < y.1 := by rw [e1]; positivity
    have mono : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ Real.pi / 6 → Real.tan a ≤ Real.tan b := fun ha hab hb =>
      hab.eq_or_lt.elim (fun e => (congrArg _ e).le) fun l => (Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two ha (by linarith) l).le
    have tu : Real.tan u ≤ 1 / √3 := by rw [← Real.tan_pi_div_six]; exact mono (h0.trans a1) (a2.le.trans hu) le_rfl
    have tu0 : 0 ≤ Real.tan u := t0.trans (mono h0 a1 (a2.le.trans hu))
    refine ⟨⟨near_sector (by rw [e2]; positivity) ?_ hn, ?_⟩, ?_, ?_⟩
    · have : Real.tan u / √3 ≤ 1 / 3 := by
        calc _ ≤ 1 / √3 / √3 := by gcongr
          _ = 1 / √3 ^ 2 := by field_simp
          _ = _ := by rw [s3]
      rw [e2]; nlinarith
    · have := hh 1 0; norm_num [SigmaFourteen.ip, nsq, latPt] at this; linarith
    · rw [e2]; exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mono h0 a1 (a2.le.trans hu)) s0.le) y0.le
    · rw [e2]; exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mono (h0.trans a1) a2.le hu) s0.le) y0.le
  have mt : Real.tan u₀ / √3 ≤ Real.tan u₁ / √3 := div_le_div_of_nonneg_right (h01.eq_or_lt.elim (fun e => (congrArg _ e).le) fun l =>
    (Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two h0 (by linarith) l).le) s0.le
  have sv := strip_vol (δ := 0.675 * C.r1) mt
  have V : volume.real (R ∩ {y | Near C y}) ≤ 0.675 * C.r1 * (4 / 3 * (2 * (2 * Real.pi * uh / NA)) / √3) := by
    have tt := tan_sub_le h0 h01 hu
    refine (ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by positivity) (sub_nonneg.2 mt)) ((measure_mono sub).trans sv)).trans ?_
    rw [← sub_div]; gcongr; linarith
  have pv : 0 < volume.real R := ENNReal.toReal_pos hR.pos (PartA2.ne_top_of_subset hR.hex)
  have pn : (0 : ℝ) < NA := by norm_num [NA]
  have k : (9 : ℝ) * C.rp * uh * (STEP + 1) ≤ 1280 * v0 * m := by
    have := Nat.le_of_ble_eq_true h
    simp only [mul', add'] at this; exact_mod_cast this
  have st : 2 * Real.pi * 2 ^ 40 / NA ≤ STEP + 1 := by
    have := unit_mem.2; rw [TU_eq] at this
    have ps : (0 : ℝ) < STEP := by norm_num [STEP]
    have e : 2 * Real.pi * 2 ^ 40 / NA = 2 * Real.pi * 2 ^ 40 / (NA * STEP) * STEP := by field_simp
    have ss : (STEP : ℝ) ≤ 2 ^ 32 := by norm_num [STEP]
    rw [e]; refine (mul_le_mul_of_nonneg_right this ps.le).trans ?_
    linarith
  have e : (nu R).real {y | Near C y} = (volume.real R)⁻¹ * volume.real (R ∩ {y | Near C y}) := by
    rw [measureReal_def, ProbabilityTheory.cond_apply hR.meas, ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def]
  rw [e, inv_mul_le_iff₀ pv]
  refine V.trans ?_
  have v0' : (0 : ℝ) < v0 := by exact_mod_cast hv0
  have k2 : (9 : ℝ) * C.rp * uh * (2 * Real.pi * 2 ^ 40 / NA) ≤ 1280 * (2 ^ 40 * √3 * volume.real R) * m :=
    (mul_le_mul_of_nonneg_left st (by positivity)).trans (k.trans (by gcongr))
  have e2 : 0.675 * C.r1 * (4 / 3 * (2 * (2 * Real.pi * uh / NA)) / √3) = 9 * C.rp * uh * (2 * Real.pi * 2 ^ 40 / NA) / (5 * 2 ^ 68 * √3) := by
    unfold Cell.r1; field_simp; ring
  rw [e2, div_le_iff₀ (by positivity)]
  refine k2.trans (le_of_eq ?_)
  have : ∀ w : ℝ, 1280 * (2 ^ 40 * √3 * w) * m = w * (m / 2 ^ 20) * (5 * 2 ^ 68 * √3) := fun w => by ring
  exact this _
end SigmaFifteen.Num
