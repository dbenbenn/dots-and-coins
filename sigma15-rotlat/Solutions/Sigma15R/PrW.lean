import Solutions.Sigma15R.PrWp
import Solutions.Sigma15R.PrNs
import Solutions.Sigma15R.BesE
import Solutions.Sigma15R.BesWR
/-! # Pairs: reduction to a fundamental domain

The group of order 12 acts on `(x, ψ)`: the turn `(rotL x, ψ - π/3)` (`rotL` turns by `-60` degrees) and the reflection `(refL x, -ψ)`; with the translations of the lattice in `x`
every `(x, ψ)` is moved to `[0, 2] × [0, 1] × [0, π/6]`. The left sides are invariant, and the waves are when `symOK` accepts them. -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.FarR.Sy
open MeasureTheory SigmaFourteen SigmaFourteen.Rotlat Finset SigmaFifteen SigmaFifteen.One SigmaFifteen.Bes SigmaFifteen.FarR.Pair

/-! ### The group on the points -/
theorem rotL_circ (z ψ : ℝ) : rotL (circ z ψ) = circ z (ψ - Real.pi / 3) := by
  have h3 : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have h0 : √3 ≠ (0 : ℝ) := by positivity
  ext
  · simp only [rotL, circ, Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
    field_simp; linear_combination (-(z * Real.sin ψ)) * h3
  · simp only [rotL, circ, Real.sin_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
    field_simp
theorem refL_circ (z ψ : ℝ) : refL (circ z ψ) = circ z (-ψ) := by
  ext <;> simp [refL, circ, neg_div]
theorem rotL_sub (x y : PQ) : rotL (x - y) = rotL x - rotL y := by ext <;> simp only [rotL, Prod.fst_sub, Prod.snd_sub] <;> ring
theorem refL_sub (x y : PQ) : refL (x - y) = refL x - refL y := by ext <;> simp only [refL, Prod.fst_sub, Prod.snd_sub] <;> ring
theorem rotL_neg (x : PQ) : rotL (-x) = -rotL x := by ext <;> simp only [rotL, Prod.fst_neg, Prod.snd_neg] <;> ring
theorem refL_neg (x : PQ) : refL (-x) = -refL x := by ext <;> simp only [refL, Prod.fst_neg, Prod.snd_neg]

theorem isLat_rot {x : PQ} (h : isLat (rotL x)) : isLat x := by
  obtain ⟨i, j, h⟩ := h
  have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
  simp only [rotL, latPt] at h1 h2
  refine ⟨-j, i + j, ?_⟩
  ext <;> simp only [latPt] <;> push_cast <;> linarith
theorem isLat_ref {x : PQ} (h : isLat (refL x)) : isLat x := by
  obtain ⟨i, j, h⟩ := h
  have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
  simp only [refL, latPt] at h1 h2
  refine ⟨i + j, -j, ?_⟩
  ext <;> simp only [latPt] <;> push_cast <;> linarith
theorem isLat_add {x : PQ} {i j : ℤ} (h : isLat (x + latPt i j)) : isLat x := by
  obtain ⟨a, b, h⟩ := h
  exact ⟨a - i, b - j, by rw [← add_right_cancel_iff (a := latPt i j), h]; ext <;> simp [latPt] <;> ring⟩

/-! ### The left sides -/
theorem Fp_rot (x y : PQ) : Fp (rotL x) (rotL y) = Fp x y := by
  have e : ∀ x : PQ, rotL (rotL (rotL (rotL (rotL (rotL x))))) = x := fun x => by ext <;> simp only [rotL] <;> ring
  rw [Fp_eq, Fp_eq]
  simp only [sum_range_succ, range_zero, sum_empty, Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id, e]
  ring
theorem Fp_ref (x y : PQ) : Fp (refL x) (refL y) = Fp x y := by
  have e0 : ∀ x : PQ, refL (refL x) = x := fun x => by ext <;> simp only [refL] <;> ring
  have e1 : ∀ x : PQ, rotL (refL x) = refL (rotL (rotL (rotL (rotL (rotL x))))) := fun x => by ext <;> simp only [rotL, refL] <;> ring
  have e : ∀ x : PQ, rotL (rotL (rotL (rotL (rotL (rotL x))))) = x := fun x => by ext <;> simp only [rotL] <;> ring
  rw [Fp_eq, Fp_eq]
  simp only [sum_range_succ, range_zero, sum_empty, Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id, e1, e, e0]
  ring
theorem Fp_add (x y : PQ) (i j : ℤ) : Fp (x + latPt i j) y = Fp x y := by
  have h := Fp_add_lat x y i j 0 0
  rwa [show latPt 0 0 = 0 by ext <;> simp [latPt], add_zero] at h
theorem Hs_rot (x w : PQ) : Hs (rotL x) (rotL w) = Hs x w := by
  unfold Hs; rw [← rotL_sub, ← rotL_neg, Fp_rot, Fp_rot, Fp_rot]
theorem Hs_ref (x w : PQ) : Hs (refL x) (refL w) = Hs x w := by
  unfold Hs; rw [← refL_sub, ← refL_neg, Fp_ref, Fp_ref, Fp_ref]
theorem Hs_add (x w : PQ) (i j : ℤ) : Hs (x + latPt i j) w = Hs x w := by
  unfold Hs; rw [add_sub_right_comm, Fp_add, Fp_add, Fp_add_lat]

/-! ### The waves -/
/-- the value of a wave -/
def wv (x : PQ) (ψ : ℝ) (w : WD) : ℝ := (w.C : ℝ) / 2 ^ 30 * Real.cos (phs w.a w.b w.m x ψ) + (w.D : ℝ) / 2 ^ 30 * Real.sin (phs w.a w.b w.m x ψ)
theorem TP_wv (p : ℝ) (l : List WD) (x : PQ) (ψ : ℝ) : TP p (wavesR l) x ψ = p + (l.map (wv x ψ)).sum := by
  unfold TP wavesR; rw [List.map_map]; rfl

/-- the direction of a turned frequency -/
theorem ch_rot {a b a' b' : ℤ} (h1 : 2 * a' = a - b) (h2 : 2 * b' = 3 * a + b) (h0 : ¬(a = 0 ∧ b = 0)) : ∃ k : ℤ, ch a' b' = ch a b + Real.pi / 3 + k * (2 * Real.pi) := by
  have h3 : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have s0 : √3 ≠ (0 : ℝ) := by positivity
  have r1 : (a' : ℝ) = (a - b) / 2 := by have : (2 : ℝ) * a' = a - b := by exact_mod_cast h1
                                         linarith
  have r2 : (b' : ℝ) = (3 * a + b) / 2 := by have : (2 : ℝ) * b' = 3 * a + b := by exact_mod_cast h2
                                             linarith
  have hz : (⟨a, b / √3⟩ : ℂ) ≠ 0 := fun h => h0 (by
    have e1 := congrArg Complex.re h; have e2 := congrArg Complex.im h
    simp only [Complex.zero_re, Complex.zero_im, div_eq_zero_iff, s0, or_false] at e1 e2
    exact ⟨by exact_mod_cast e1, by exact_mod_cast e2⟩)
  have hu : Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) = ⟨1 / 2, √3 / 2⟩ := by
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three]
    · rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_three]
  have e : (⟨a', b' / √3⟩ : ℂ) = Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) * ⟨a, b / √3⟩ := by
    rw [hu, r1, r2]
    apply Complex.ext
    · simp only [Complex.mul_re]; field_simp
    · simp only [Complex.mul_im]; field_simp; linear_combination (-(a : ℝ)) * h3
  have pi := Real.pi_pos
  have ha : (Complex.exp ((Real.pi / 3 : ℝ) * Complex.I)).arg = Real.pi / 3 := by
    rw [Complex.arg_exp_mul_I, toIocMod_eq_self]; constructor <;> linarith
  have k := Complex.arg_mul_coe_angle (Complex.exp_ne_zero ((Real.pi / 3 : ℝ) * Complex.I)) hz
  rw [← e, ha, ← Real.Angle.coe_add, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at k
  obtain ⟨k, hk⟩ := k
  exact ⟨k, by unfold ch; linarith⟩
/-- the direction of a reflected frequency -/
theorem ch_ref {a b : ℤ} (h0 : ¬(a = 0 ∧ b = 0)) : ∃ k : ℤ, ch (-a) b = Real.pi - ch a b + k * (2 * Real.pi) := by
  have s0 : √3 ≠ (0 : ℝ) := by positivity
  have hz : (⟨a, b / √3⟩ : ℂ) ≠ 0 := fun h => h0 (by
    have e1 := congrArg Complex.re h; have e2 := congrArg Complex.im h
    simp only [Complex.zero_re, Complex.zero_im, div_eq_zero_iff, s0, or_false] at e1 e2
    exact ⟨by exact_mod_cast e1, by exact_mod_cast e2⟩)
  have e : (⟨((-a : ℤ) : ℝ), b / √3⟩ : ℂ) = -(starRingEnd ℂ) ⟨a, b / √3⟩ := by
    apply Complex.ext <;> simp
  have k := Complex.arg_neg_coe_angle (x := (starRingEnd ℂ) ⟨a, b / √3⟩) (by simpa using hz)
  rw [← e, Complex.arg_conj_coe_angle, ← Real.Angle.coe_neg, ← Real.Angle.coe_add, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at k
  obtain ⟨k, hk⟩ := k
  exact ⟨k, by unfold ch; linarith⟩

theorem cs_int {u v : ℝ} (n : ℤ) (h : u = v + n * (2 * Real.pi)) : Real.cos u = Real.cos v ∧ Real.sin u = Real.sin v := by
  rw [h]; exact ⟨Real.cos_add_int_mul_two_pi _ _, Real.sin_add_int_mul_two_pi _ _⟩

theorem okW_spec {w : WD} (h : okW w = true) : (w.a + w.b) % 2 = 0 ∧ (w.a = 0 ∧ w.b = 0 → w.m % 6 = 0 ∧ w.D = 0) := by
  simp only [okW, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  refine ⟨h.1, fun h0 => ?_⟩
  rcases h.2 with (h | h) | h
  · exact absurd h0.1 h
  · exact absurd h0.2 h
  · exact h

theorem wv_add {w : WD} (h : okW w = true) (x : PQ) (ψ : ℝ) (i j : ℤ) : wv (x + latPt i j) ψ w = wv x ψ w := by
  obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero (okW_spec h).1
  have hc : (w.a : ℝ) + w.b = 2 * c := by exact_mod_cast hc
  obtain ⟨e1, e2⟩ := cs_int (u := phs w.a w.b w.m (x + latPt i j) ψ) (v := phs w.a w.b w.m x ψ) (w.a * i + c * j) (by
    unfold phs; simp only [latPt, Prod.fst_add, Prod.snd_add]; push_cast; linear_combination (Real.pi * j) * hc)
  unfold wv; rw [e1, e2]
theorem wv_rot {w : WD} (h : okW w = true) (x : PQ) (ψ : ℝ) : wv (rotL x) (ψ - Real.pi / 3) w = wv x ψ (rotW w) := by
  obtain ⟨p, z⟩ := okW_spec h
  have h1 : 2 * ((w.a - w.b) / 2) = w.a - w.b := by omega
  have h2 : 2 * ((3 * w.a + w.b) / 2) = 3 * w.a + w.b := by omega
  have r1 : (2 : ℝ) * (((w.a - w.b) / 2 : ℤ) : ℝ) = w.a - w.b := by exact_mod_cast h1
  have r2 : (2 : ℝ) * (((3 * w.a + w.b) / 2 : ℤ) : ℝ) = 3 * w.a + w.b := by exact_mod_cast h2
  have key : ∃ n : ℤ, phs w.a w.b w.m (rotL x) (ψ - Real.pi / 3) = phs ((w.a - w.b) / 2) ((3 * w.a + w.b) / 2) w.m x ψ + n * (2 * Real.pi) := by
    by_cases h0 : w.a = 0 ∧ w.b = 0
    · obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero (z h0).1
      have hc : (w.m : ℝ) = 6 * c := by exact_mod_cast hc
      refine ⟨-c, ?_⟩
      unfold phs; rw [h0.1, h0.2, hc]; simp; ring
    · obtain ⟨k, hk⟩ := ch_rot h1 h2 h0
      refine ⟨w.m * k, ?_⟩
      unfold phs; rw [hk]; simp only [rotL]; push_cast
      linear_combination (-(Real.pi * x.1) / 2) * r1 - (Real.pi * x.2 / 2) * r2
  obtain ⟨n, hn⟩ := key
  obtain ⟨e1, e2⟩ := cs_int n hn
  unfold wv rotW; dsimp only; rw [e1, e2]
theorem wv_ref {w : WD} (h : okW w = true) (x : PQ) (ψ : ℝ) : wv (refL x) (-ψ) w = wv x ψ (refW w) := by
  obtain ⟨p, z⟩ := okW_spec h
  have key : ∃ n : ℤ, phs w.a w.b w.m (refL x) (-ψ) = -phs (-w.a) w.b w.m x ψ + n * (2 * Real.pi) := by
    by_cases h0 : w.a = 0 ∧ w.b = 0
    · obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero (z h0).1
      have hc : (w.m : ℝ) = 6 * c := by exact_mod_cast hc
      refine ⟨-(3 * c), ?_⟩
      have c0 : ch 0 0 = 0 := by unfold ch; rw [show (⟨((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ) / √3⟩ : ℂ) = 0 by apply Complex.ext <;> simp, Complex.arg_zero]
      unfold phs; rw [h0.1, h0.2, neg_zero, hc, c0]; push_cast; ring
    · obtain ⟨k, hk⟩ := ch_ref h0
      refine ⟨-(w.m * (k + 1)), ?_⟩
      unfold phs; rw [hk]; simp only [refL]; push_cast; ring
  obtain ⟨n, hn⟩ := key
  obtain ⟨e1, e2⟩ := cs_int n hn
  unfold wv refW; dsimp only; rw [e1, e2, Real.cos_neg, Real.sin_neg]; push_cast; ring

theorem eqW_eq : ∀ {l r : List WD}, eqW l r = true → l = r
  | [], [], _ => rfl
  | v :: l, w :: r, h => by
    unfold eqW at h; split at h
    · rename_i e; rw [e, eqW_eq h]
    · cases h
  | [], _ :: _, h => by simp [eqW] at h
  | _ :: _, [], h => by simp [eqW] at h
theorem srtW_perm (l : List WD) : (srtW l).Perm l := List.mergeSort_perm _ _
theorem symOK_spec {l : List WD} (h : symOK l = true) : (∀ w ∈ l.filter nzW, okW w = true) ∧ ((l.filter nzW).map rotW).Perm (l.filter nzW) ∧ ((l.filter nzW).map refW).Perm (l.filter nzW) := by
  unfold symOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨List.all_eq_true.1 h1, (srtW_perm _).symm.trans ((eqW_eq h2) ▸ srtW_perm _), (srtW_perm _).symm.trans ((eqW_eq h3) ▸ srtW_perm _)⟩
theorem sum_nz (x : PQ) (ψ : ℝ) (l : List WD) : (l.map (wv x ψ)).sum = ((l.filter nzW).map (wv x ψ)).sum := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    rw [List.map_cons, List.sum_cons, List.filter_cons, ih]
    split
    · rw [List.map_cons, List.sum_cons]
    · rename_i h
      simp only [nzW, Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, not_not] at h
      unfold wv; rw [h.1, h.2]; simp

/-- **the waves are periodic** -/
theorem TP_add {l : List WD} (h : symOK l = true) (p : ℝ) (x : PQ) (ψ : ℝ) (i j : ℤ) : TP p (wavesR l) (x + latPt i j) ψ = TP p (wavesR l) x ψ := by
  rw [TP_wv, TP_wv, sum_nz, sum_nz x]
  exact congrArg (fun t => p + List.sum t) (List.map_congr_left fun w hw => wv_add ((symOK_spec h).1 w hw) x ψ i j)
/-- **the turn** -/
theorem TP_rot {l : List WD} (h : symOK l = true) (p : ℝ) (x : PQ) (ψ : ℝ) : TP p (wavesR l) (rotL x) (ψ - Real.pi / 3) = TP p (wavesR l) x ψ := by
  obtain ⟨h1, h2, -⟩ := symOK_spec h
  rw [TP_wv, TP_wv, sum_nz, sum_nz x, List.map_congr_left fun w hw => wv_rot (h1 w hw) x ψ, ← (h2.map (wv x ψ)).sum_eq, List.map_map]; rfl
/-- **the reflection** -/
theorem TP_ref {l : List WD} (h : symOK l = true) (p : ℝ) (x : PQ) (ψ : ℝ) : TP p (wavesR l) (refL x) (-ψ) = TP p (wavesR l) x ψ := by
  obtain ⟨h1, -, h2⟩ := symOK_spec h
  rw [TP_wv, TP_wv, sum_nz, sum_nz x, List.map_congr_left fun w hw => wv_ref (h1 w hw) x ψ, ← (h2.map (wv x ψ)).sum_eq, List.map_map]; rfl

/-! ### The reduction -/
/-- **fundamental domain**: a property that passes back along the generators holds everywhere if it holds on `[0, 2] × [0, 1] × [0, π/6]` -/
theorem fund {Q : PQ → ℝ → Prop} (hT : ∀ x ψ (i j : ℤ), Q (x + latPt i j) ψ → Q x ψ) (hR : ∀ x ψ, Q (rotL x) (ψ - Real.pi / 3) → Q x ψ) (hF : ∀ x ψ, Q (refL x) (-ψ) → Q x ψ)
    (H : ∀ (x : PQ) (ψ : ℝ), 0 ≤ x.1 → x.1 ≤ 2 → 0 ≤ x.2 → x.2 ≤ 1 → 0 ≤ ψ → ψ ≤ Real.pi / 6 → Q x ψ) : ∀ x ψ, Q x ψ := by
  have pi := Real.pi_pos
  have s1 : ∀ x ψ, 0 ≤ ψ → ψ ≤ Real.pi / 6 → Q x ψ := fun x ψ h0 h1 => by
    refine hT x ψ (-⌊(x.1 - ⌊x.2⌋) / 2⌋) (-⌊x.2⌋) (H _ ψ ?_ ?_ ?_ ?_ h0 h1) <;> simp only [latPt, Prod.fst_add, Prod.snd_add] <;> push_cast <;>
      linarith [Int.floor_le x.2, Int.lt_floor_add_one x.2, Int.floor_le ((x.1 - ⌊x.2⌋) / 2), Int.lt_floor_add_one ((x.1 - ⌊x.2⌋) / 2)]
  have s2 : ∀ x ψ, 0 ≤ ψ → ψ ≤ Real.pi / 3 → Q x ψ := fun x ψ h0 h1 => by
    rcases le_total ψ (Real.pi / 6) with h | h
    · exact s1 x ψ h0 h
    · exact hR _ _ (hF _ _ (s1 _ _ (by linarith) (by linarith)))
  have s3 : ∀ (n : ℕ) x ψ, 0 ≤ ψ → ψ ≤ (n + 1) * (Real.pi / 3) → Q x ψ := fun n => by
    induction n with
    | zero => intro x ψ h0 h1; exact s2 x ψ h0 (by simpa using h1)
    | succ n ih =>
      intro x ψ h0 h1
      rcases le_total ψ (Real.pi / 3) with h | h
      · exact s2 x ψ h0 h
      · refine hR _ _ (ih _ _ (by linarith) ?_)
        push_cast at h1; linarith
  have s4 : ∀ x ψ, 0 ≤ ψ → Q x ψ := fun x ψ h0 => by
    obtain ⟨n, hn⟩ := exists_nat_ge (ψ / (Real.pi / 3))
    rw [div_le_iff₀ (by positivity)] at hn
    exact s3 n x ψ h0 (by linarith)
  intro x ψ
  rcases le_total 0 ψ with h | h
  · exact s4 x ψ h
  · exact hF _ _ (s4 _ _ (by linarith))

variable {a b p0 p1 : ℝ} {l0 l1 : List WD}
/-- **the inequality of J on the fundamental domain gives it everywhere** -/
theorem reduceJ (hs0 : symOK l0 = true) (hs1 : symOK l1 = true)
    (H : ∀ z ∈ Set.Icc a b, ∀ (x : PQ) (ψ : ℝ), 0 ≤ x.1 → x.1 ≤ 2 → 0 ≤ x.2 → x.2 ≤ 1 → 0 ≤ ψ → ψ ≤ Real.pi / 6 → ¬ isLat x → ¬ isLat (circ z ψ) → ¬ isLat (x - circ z ψ) →
      FarR.Hs x (circ z ψ) ≤ Bes.lin a b (TP p0 (wavesR l0) x ψ) (TP p1 (wavesR l1) x ψ) z) :
    ∀ z ∈ Set.Icc a b, ∀ (x : PQ) (ψ : ℝ), ¬ isLat x → ¬ isLat (circ z ψ) → ¬ isLat (x - circ z ψ) →
      FarR.Hs x (circ z ψ) ≤ Bes.lin a b (TP p0 (wavesR l0) x ψ) (TP p1 (wavesR l1) x ψ) z := fun z hz => by
  refine fund (fun x ψ i j h n1 n2 n3 => ?_) (fun x ψ h n1 n2 n3 => ?_) (fun x ψ h n1 n2 n3 => ?_) (H z hz)
  · have h := h (fun h => n1 (isLat_add h)) n2 (fun h => n3 (isLat_add (i := i) (j := j) (by rwa [add_sub_right_comm] at h)))
    rwa [Hs_add, TP_add hs0, TP_add hs1] at h
  · rw [← rotL_circ, ← rotL_sub, Hs_rot, TP_rot hs0, TP_rot hs1] at h
    exact h (fun h => n1 (isLat_rot h)) (fun h => n2 (isLat_rot h)) (fun h => n3 (isLat_rot h))
  · rw [← refL_circ, ← refL_sub, Hs_ref, TP_ref hs0, TP_ref hs1] at h
    exact h (fun h => n1 (isLat_ref h)) (fun h => n2 (isLat_ref h)) (fun h => n3 (isLat_ref h))
/-- **the same for E** -/
theorem reduceE (hs0 : symOK l0 = true) (hs1 : symOK l1 = true)
    (H : ∀ z ∈ Set.Icc a b, ∀ (x : PQ) (ψ : ℝ), 0 ≤ x.1 → x.1 ≤ 2 → 0 ≤ x.2 → x.2 ≤ 1 → 0 ≤ ψ → ψ ≤ Real.pi / 6 → ¬ isLat x → ¬ isLat (circ z ψ) →
      Fp x (circ z ψ) ≤ Bes.lin a b (TP p0 (wavesR l0) x ψ) (TP p1 (wavesR l1) x ψ) z) :
    ∀ z ∈ Set.Icc a b, ∀ (x : PQ) (ψ : ℝ), ¬ isLat x → ¬ isLat (circ z ψ) →
      Fp x (circ z ψ) ≤ Bes.lin a b (TP p0 (wavesR l0) x ψ) (TP p1 (wavesR l1) x ψ) z := fun z hz => by
  refine fund (fun x ψ i j h n1 n2 => ?_) (fun x ψ h n1 n2 => ?_) (fun x ψ h n1 n2 => ?_) (H z hz)
  · have h := h (fun h => n1 (isLat_add h)) n2
    rwa [Fp_add, TP_add hs0, TP_add hs1] at h
  · rw [← rotL_circ, Fp_rot, TP_rot hs0, TP_rot hs1] at h
    exact h (fun h => n1 (isLat_rot h)) (fun h => n2 (isLat_rot h))
  · rw [← refL_circ, Fp_ref, TP_ref hs0, TP_ref hs1] at h
    exact h (fun h => n1 (isLat_ref h)) (fun h => n2 (isLat_ref h))
end SigmaFifteen.FarR.Sy
#print axioms SigmaFifteen.FarR.Sy.reduceJ
#print axioms SigmaFifteen.FarR.Sy.reduceE
