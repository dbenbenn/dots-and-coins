import Solutions.Sigma14.PartI1
/-!
# The mean excess for tiny radii is not small

Near a corner of the hexagon only the copy near `0` can cut, and of `x` and `-x` at most one cuts a given point.
-/
set_option autoImplicit false
namespace SigmaFourteen.PartS3
open MeasureTheory Set PartC1 PartC2 Check PartD PartG PartI

noncomputable section

/-- a strip of the corner region -/
def St (k : ℕ) (a b : ℝ) : Set PQ := Ico (895 / 1000 + 2 / 100 * (k : ℝ)) (895 / 1000 + 2 / 100 * ((k : ℝ) + 1)) ×ˢ Icc a b

def lo : ℕ → ℝ
  | 0 => 2939 / 10000 | 1 => 2726 / 10000 | 2 => 2489 / 10000 | 3 => 2221 / 10000 | _ => 1910 / 10000
def hi : ℕ → ℝ
  | 0 => 2983 / 10000 | 1 => 3050 / 10000 | 2 => 3116 / 10000 | 3 => 3183 / 10000 | _ => 3250 / 10000

/-- the corner region -/
def D : Set PQ := ⋃ k ∈ Finset.range 5, St k (lo k) (hi k)

lemma D_prop {y : PQ} (h : y ∈ D) : 0 ≤ y.2 ∧ 3 * y.2 ≤ y.1 ∧ y.1 ≤ 995 / 1000 ∧ cap < nsq y := by
  simp only [D, mem_iUnion, Finset.mem_range] at h
  obtain ⟨k, hk, ⟨h1, h2⟩, h3, h4⟩ := h
  obtain ⟨p, q⟩ := y
  simp only [nsq, cap] at *
  interval_cases k <;> norm_num [lo, hi] at h1 h2 h3 h4 ⊢ <;> refine ⟨by linarith, by linarith, by linarith, by nlinarith⟩

lemma vol_St (k : ℕ) {a b : ℝ} (h : a ≤ b) : volume.real (St k a b) = 2 / 100 * (b - a) := by
  unfold St
  rw [Measure.volume_eq_prod, measureReal_prod_prod, Real.volume_real_Ico_of_le (by linarith), Real.volume_real_Icc_of_le h]
  ring

lemma vol_D : volume.real D = 6594 / 1000000 := by
  have fin : ∀ k ∈ Finset.range 5, volume (St k (lo k) (hi k)) ≠ ⊤ := by
    intro k _
    unfold St
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  unfold D
  rw [measureReal_biUnion_finset (h := fin)]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [vol_St 0 (by norm_num [lo, hi]), vol_St 1 (by norm_num [lo, hi]), vol_St 2 (by norm_num [lo, hi]), vol_St 3 (by norm_num [lo, hi]),
      vol_St 4 (by norm_num [lo, hi])]
    norm_num [lo, hi]
  · intro i _ j _ hij
    refine Set.disjoint_left.2 fun y h1 h2 => ?_
    obtain ⟨⟨a1, a2⟩, _⟩ := h1
    obtain ⟨⟨b1, b2⟩, _⟩ := h2
    rcases lt_or_gt_of_ne hij with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith
  · exact fun k _ => measurableSet_Ico.prod measurableSet_Icc

lemma cut {x y : PQ} (hy : y ∈ D) (hx : nsq x ≤ (1 / 500) ^ 2) (h0 : 0 < nsq x) (hs : ip y x ≤ 0) : y ∈ ESet x ∩ Sec := by
  obtain ⟨h1, h2, h3, h4⟩ := D_prop hy
  have hp : 0 < y.1 := by
    by_contra h
    have e1 : y.1 = 0 := by linarith
    have e2 : y.2 = 0 := by linarith
    simp [nsq, e1, e2, cap] at h4; norm_num at h4
  have hsec : y ∈ Cone 0 (1 / 3) := ⟨hp, by linarith, by linarith⟩
  have x1 : |x.1| ≤ 1 / 500 := abs_le_of_sq_le_sq (by unfold nsq at hx; nlinarith [sq_nonneg x.2]) (by norm_num)
  have x2 : |x.2| ≤ 1 / 500 := abs_le_of_sq_le_sq (by unfold nsq at hx; nlinarith [sq_nonneg x.1, sq_nonneg x.2]) (by norm_num)
  refine ⟨ED_sub (x1.trans (by norm_num)) (x2.trans (by norm_num)) ⟨⟨mem_Hex_of h1 h2 (by linarith), h4, ?_⟩, hsec⟩, hsec⟩
  have p1 : |y.1 * x.1| ≤ 1 / 500 := by
    rw [abs_mul, abs_of_pos hp]; nlinarith [abs_nonneg x.1]
  have p2 : |y.2 * x.2| ≤ 1 / 500 / 3 := by
    rw [abs_mul, abs_of_nonneg h1]; nlinarith [abs_nonneg x.2]
  rw [abs_le] at x1 x2 p1 p2
  rintro z ⟨c, hc, rfl⟩
  have fin : ∀ a b : ℕ, ((a : ℝ) - 16, (b : ℝ) - 16) = ((2 : ℝ), (0 : ℝ)) ∨ ((a : ℝ) - 16, (b : ℝ) - 16) = ((1 : ℝ), (1 : ℝ)) ∨
      ((a : ℝ) - 16, (b : ℝ) - 16) = ((1 : ℝ), (-1 : ℝ)) ∨ ((a : ℝ) - 16, (b : ℝ) - 16) = ((0 : ℝ), (0 : ℝ)) →
      2 * ip y (x + cpv ⟨a * U, b * U⟩) < nsq (x + cpv ⟨a * U, b * U⟩) := by
    intro a b h
    rw [cpv_mul]
    rcases h with h | h | h | h <;> rw [h] <;> simp only [ip, nsq, Prod.fst_add, Prod.snd_add] at *
    · nlinarith [sq_nonneg x.1, sq_nonneg x.2]
    · nlinarith [sq_nonneg x.1, sq_nonneg x.2]
    · nlinarith [sq_nonneg x.1, sq_nonneg x.2]
    · simp only [add_zero]; linarith
  unfold E4 at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact fin 16 16 (by norm_num)
  · exact fin 18 16 (by norm_num)
  · exact fin 17 17 (by norm_num)
  · exact fin 17 15 (by norm_num)

/-- one sector for `x` and one for `-x` -/
lemma pair {x : PQ} (hx : nsq x ≤ (1 / 500) ^ 2) (h0 : 0 < nsq x) :
    6594 / 1000000 ≤ volume.real (ESet x ∩ Sec) + volume.real (ESet (-x) ∩ Sec) := by
  have en : nsq (-x) = nsq x := by simp [nsq]
  have sub : D ⊆ (ESet x ∩ Sec) ∪ (ESet (-x) ∩ Sec) := by
    intro y hy
    rcases le_total (ip y x) 0 with h | h
    · exact Or.inl (cut hy hx h0 h)
    · refine Or.inr (cut hy (en ▸ hx) (en ▸ h0) ?_)
      simp only [ip, Prod.fst_neg, Prod.snd_neg] at *; linarith
  rw [← vol_D]
  exact (measureReal_mono sub (PartA2.ne_top_of_subset fun y h => h.elim (fun h => h.1.1) fun h => h.1.1)).trans (measureReal_union_le _ _)

theorem E_small {x : PQ} (hx : nsq x ≤ (1 / 500) ^ 2) (h0 : 0 < nsq x) : 39564 / 1000000 ≤ E x := by
  have r3 : ∀ z : PQ, rotL (rotL (rotL z)) = -z := fun z => by ext <;> simp only [rotL, Prod.fst_neg, Prod.snd_neg] <;> ring
  have rf : ∀ z : PQ, refL (-z) = -refL z := fun z => by ext <;> simp [refL]
  have n1 : ∀ z : PQ, nsq (rotL z) = nsq z := sym_rotL.nsq
  have n2 : ∀ z : PQ, nsq (refL z) = nsq z := sym_refL.nsq
  have s := sectors_le_E x
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Function.iterate_succ_apply', Function.iterate_zero_apply, r3, rf] at s
  have e1 : rotL (-x) = -rotL x := by ext <;> simp only [rotL, Prod.fst_neg, Prod.snd_neg] <;> ring
  have e2 : rotL (-rotL x) = -rotL (rotL x) := by ext <;> simp only [rotL, Prod.fst_neg, Prod.snd_neg] <;> ring
  simp only [e1, e2, rf] at s
  have a := pair (x := x) hx h0
  have b := pair (x := rotL x) (by rwa [n1]) (by rwa [n1])
  have c := pair (x := rotL (rotL x)) (by rwa [n1, n1]) (by rwa [n1, n1])
  have a' := pair (x := refL x) (by rwa [n2]) (by rwa [n2])
  have b' := pair (x := refL (rotL x)) (by rwa [n2, n1]) (by rwa [n2, n1])
  have c' := pair (x := refL (rotL (rotL x))) (by rwa [n2, n1, n1]) (by rwa [n2, n1, n1])
  linarith

/-- the statement fails at `r = 0`, where the copy covers its own cell -/
theorem Ebar_small (r : ℝ) (h0 : 0 < r) (hr : r ≤ 1 / 500) : 39564 / 1000000 ≤ Ebar r := by
  have hpi := Real.pi_pos
  have h : ∀ α ∈ Icc (0 : ℝ) (2 * Real.pi), 39564 / 1000000 ≤ E (circ r α) := fun α _ => by
    have e := PartD.nsq_circ r α
    exact E_small (by rw [e]; gcongr) (by rw [e]; positivity)
  have := intervalIntegral.integral_mono_on (by positivity) intervalIntegrable_const (PartA2.intervalIntegrable_E_circ r _ _) h
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at this
  unfold Ebar
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith

end
end SigmaFourteen.PartS3
