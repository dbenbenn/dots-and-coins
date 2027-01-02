import Solutions.Sigma15R.OneSemK
/-! # One far partner: semantics of the program, part L (the value `edgeV` of the edge of `M`) -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace SigmaFifteen.FarR.OneB
open SigmaFourteen SigmaFourteen.Rotlat SigmaFifteen I64 MeasureTheory

/-! ### Integrals that vanish on one side -/
theorem int_cut_up {f : ℝ → ℝ} {t0 t1 τ C : ℝ} (h01 : t0 ≤ t1) (hf : IntervalIntegrable f volume t0 t1) (hC0 : 0 ≤ C)
    (hC : ∀ t, t0 < t → t < t1 → f t ≤ C) (hz : ∀ t, t0 < t → t < t1 → t < τ → f t ≤ 0) :
    ∫ t in t0..t1, f t ≤ C * max 0 (t1 - τ) := by
  set m := max t0 (min τ t1) with hm
  have m0 : t0 ≤ m := le_max_left _ _
  have m1 : m ≤ t1 := max_le h01 (min_le_right _ _)
  have i1 : IntervalIntegrable f volume t0 m := hf.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc) (by rw [Set.uIcc_of_le h01]; exact ⟨m0, m1⟩))
  have i2 : IntervalIntegrable f volume m t1 := hf.mono_set (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le h01]; exact ⟨m0, m1⟩) (Set.right_mem_uIcc))
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
  have a : ∫ t in t0..m, f t ≤ 0 := by
    have := intervalIntegral.integral_mono_on_of_le_Ioo m0 i1 (intervalIntegrable_const (c := (0 : ℝ))) fun t ht => by
      refine hz t ht.1 (lt_of_lt_of_le ht.2 m1) ?_
      have k : m ≤ max t0 τ := max_le_max le_rfl (min_le_left _ _)
      rcases lt_max_iff.1 (lt_of_lt_of_le ht.2 k) with k' | k'
      · exact absurd ht.1 (not_lt.2 k'.le)
      · exact k'
    simpa using this
  have b : ∫ t in m..t1, f t ≤ C * (t1 - m) := by
    have := intervalIntegral.integral_mono_on_of_le_Ioo m1 i2 (intervalIntegrable_const (c := C)) fun t ht => hC t (lt_of_le_of_lt m0 ht.1) ht.2
    simpa [mul_comm] using this
  have c : t1 - m ≤ max 0 (t1 - τ) := by
    rw [hm]
    rcases le_total τ t1 with k | k
    · rw [min_eq_left k]; refine le_trans ?_ (le_max_right _ _); linarith [le_max_right t0 τ]
    · rw [min_eq_right k, max_eq_right h01]; simp
  nlinarith [mul_le_mul_of_nonneg_left c hC0]

theorem int_cut_down {f : ℝ → ℝ} {t0 t1 τ C : ℝ} (h01 : t0 ≤ t1) (hf : IntervalIntegrable f volume t0 t1) (hC0 : 0 ≤ C)
    (hC : ∀ t, t0 < t → t < t1 → f t ≤ C) (hz : ∀ t, t0 < t → t < t1 → τ < t → f t ≤ 0) :
    ∫ t in t0..t1, f t ≤ C * max 0 (τ - t0) := by
  set m := min t1 (max τ t0) with hm
  have m0 : t0 ≤ m := le_min h01 (le_max_right _ _)
  have m1 : m ≤ t1 := min_le_left _ _
  have i1 : IntervalIntegrable f volume t0 m := hf.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc) (by rw [Set.uIcc_of_le h01]; exact ⟨m0, m1⟩))
  have i2 : IntervalIntegrable f volume m t1 := hf.mono_set (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le h01]; exact ⟨m0, m1⟩) (Set.right_mem_uIcc))
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
  have a : ∫ t in m..t1, f t ≤ 0 := by
    have := intervalIntegral.integral_mono_on_of_le_Ioo m1 i2 (intervalIntegrable_const (c := (0 : ℝ))) fun t ht => by
      refine hz t (lt_of_le_of_lt m0 ht.1) ht.2 ?_
      have k : min t1 τ ≤ m := min_le_min le_rfl (le_max_left _ _)
      rcases min_lt_iff.1 (lt_of_le_of_lt k ht.1) with k' | k'
      · exact absurd ht.2 (not_lt.2 k'.le)
      · exact k'
    simpa using this
  have b : ∫ t in t0..m, f t ≤ C * (m - t0) := by
    have := intervalIntegral.integral_mono_on_of_le_Ioo m0 i1 (intervalIntegrable_const (c := C)) fun t ht => hC t ht.1 (lt_of_lt_of_le ht.2 m1)
    simpa [mul_comm] using this
  have c : m - t0 ≤ max 0 (τ - t0) := by
    rw [hm]
    rcases le_total t0 τ with k | k
    · rw [max_eq_left k]; refine le_trans ?_ (le_max_right _ _); linarith [min_le_right t1 τ]
    · rw [max_eq_right k, min_eq_right h01]; simp
  nlinarith [mul_le_mul_of_nonneg_left c hC0]

/-- `max 0 ·` lies below the interpolation -/
theorem max0_lin {a b s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) : max 0 ((1 - s) * a + s * b) ≤ (1 - s) * max 0 a + s * max 0 b := by
  have := sub_nonneg.2 s1
  refine max_le (by positivity) ?_
  nlinarith [mul_le_mul_of_nonneg_left (le_max_right 0 a) this, mul_le_mul_of_nonneg_left (le_max_right 0 b) s0]
theorem max0_bil {s1 s2 : ℝ} (h1 : 0 ≤ s1) (h1' : s1 ≤ 1) (h2 : 0 ≤ s2) (h2' : s2 ≤ 1) (a00 a10 a01 a11 : ℝ) :
    max 0 (bil s1 s2 a00 a10 a01 a11) ≤ bil s1 s2 (max 0 a00) (max 0 a10) (max 0 a01) (max 0 a11) := by
  unfold bil
  refine (max0_lin h2 h2').trans ?_
  have := sub_nonneg.2 h2'
  gcongr
  · exact max0_lin h1 h1'
  · exact max0_lin h1 h1'

theorem lam_eq (U g : ℤ) (up : Bool) : ((lam U g up : ℤ) : ℝ) = if up then max 0 (1048576 - ((U : ℝ) + g)) else max 0 ((U : ℝ) + g) := by
  unfold lam
  cases up <;> simp only [if_true, Bool.false_eq_true, if_false] <;> split_ifs with h
  · rw [max_eq_left (by exact_mod_cast h)]; simp
  · rw [max_eq_right (by push_cast; exact_mod_cast (not_le.1 h).le)]; push_cast; ring
  · rw [max_eq_left (by push_cast; exact_mod_cast h)]; simp
  · rw [max_eq_right (by push_cast; exact_mod_cast (not_le.1 h).le)]; push_cast; ring

theorem edC_z (b : Bx) (j : ℕ) : (edC b j).1.z = b.x0.z + b.x1.z + ((offX j).z + (offX j).z) ∧ (edC b j).2.1.z = b.y0.z + b.y1.z + ((offY j).z + (offY j).z) ∧
    (edC b j).2.2.1.z = b.x1.z - b.x0.z ∧ (edC b j).2.2.2.z = b.y1.z - b.y0.z := by
  unfold edC; simp only [z_add, z_sub, and_self]

/-- **the edge kills**: on the far side of the place the partner `j` kills `M` -/
theorem edge_kill {k : ℕ} (hk : k < 12) {n : Nd} (hn : NdOK n) (b : Bx) {j : ℕ} (hj : j < 7) {U G1 G2 : ℤ} {up : Bool}
    (hok : edgeOK (edC b j).1.z (edC b j).2.1.z (edC b j).2.2.1.z (edC b j).2.2.2.z (VF k n).1.z (VF k n).2.1.z (sub (VF k n).2.2.1 (VF k n).1).z
      (sub (VF k n).2.2.2 (VF k n).2.1).z n.r0.z (sub n.r1 n.r0).z U G1 G2 up = true)
    {s1 s2 u : ℝ} (hp : I3 s1 s2 u)
    (hside : if up then 1048576 * u < U + G1 * (2 * s1 - 1) + G2 * (2 * s2 - 1) else U + G1 * (2 * s1 - 1) + G2 * (2 * s2 - 1) < 1048576 * u) :
    KillP k (cBx b s1 s2) (tAt n u) j := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hp
  have hD := edgeOK_kill hok (ξ1 := 2 * s1 - 1) (ξ2 := 2 * s2 - 1) (μ := 1048576 * u) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) hside
  obtain ⟨ex, ey⟩ := off_z j hj
  obtain ⟨c1, c2, c3, c4⟩ := edC_z b j
  rw [c1, c2, c3, c4] at hD
  simp only [z_sub] at hD
  set c := cBx b s1 s2 + off j with hc
  set ρ : ℝ := ((n.r0.z : ℝ) + u * ((n.r1.z : ℝ) - n.r0.z)) / 1048576 with hρ
  have e : Dξ (b.x0.z + b.x1.z + ((offX j).z + (offX j).z)) (b.y0.z + b.y1.z + ((offY j).z + (offY j).z)) (b.x1.z - b.x0.z) (b.y1.z - b.y0.z)
      (VF k n).1.z (VF k n).2.1.z ((VF k n).2.2.1.z - (VF k n).1.z) ((VF k n).2.2.2.z - (VF k n).2.1.z) n.r0.z (n.r1.z - n.r0.z) (2 * s1 - 1) (2 * s2 - 1) (1048576 * u) =
      2 ^ 74 * (ρ * nsq c - aR (VF k n).1.z (VF k n).2.1.z (VF k n).2.2.1.z (VF k n).2.2.2.z u c) := by
    simp only [hc, hρ, Dξ, nsq, aR, cBx, cP, Prod.fst_add, Prod.snd_add]
    push_cast
    rw [ex, ey]; ring
  rw [e] at hD
  have hlt : ρ * nsq c < aR (VF k n).1.z (VF k n).2.1.z (VF k n).2.2.1.z (VF k n).2.2.2.z u c := by linarith
  have hs : √(wt (tAt n u)) ≤ ρ := by
    have r0 := hn.r0; have r1 := hn.r1
    have k' := sqrt_chord (t0 := (n.j0.z : ℝ) / 3072) (t1 := (n.j1.z : ℝ) / 3072) (r0 := (n.r0.z : ℝ) / 2 ^ 20) (r1 := (n.r1.z : ℝ) / 2 ^ 20)
      (div_nonneg (by exact_mod_cast r0.1) (by norm_num)) (div_nonneg (by exact_mod_cast r1.1) (by norm_num)) r0.2 r1.2 p5 p6
    have e1 : wt (tAt n u) = 1 + 3 * ((n.j0.z : ℝ) / 3072 + u * ((n.j1.z : ℝ) / 3072 - (n.j0.z : ℝ) / 3072)) ^ 2 := by unfold wt tAt; ring_nf
    rw [e1]; refine k'.trans (le_of_eq ?_); rw [hρ]; ring
  unfold KillP
  rw [← hc, aa_ends hk n u c]
  calc √(wt (tAt n u)) * nsq c ≤ ρ * nsq c := mul_le_mul_of_nonneg_right hs (nsq_nonneg' _)
    _ < _ := hlt
end SigmaFifteen.FarR.OneB
