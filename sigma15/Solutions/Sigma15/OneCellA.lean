import Solutions.Sigma15.OneSpec
/-! # The one-partner bound by arcs: sums over boxes (assembly, first part) -/
set_option autoImplicit false
open MeasureTheory SigmaFourteen Finset
namespace SigmaFifteen.One
open SigmaFifteen SigmaFifteen.OneArc
noncomputable section

/-! ### Accumulators -/
/-- the affine function that is stored -/
def Acc.val (S : Acc) (ε : ℝ) : ℝ := S.A + ((S.p : ℝ) - S.m) * ε

theorem cfl_le (n m : ℕ) : ((n / m : ℕ) : ℝ) ≤ (n : ℝ) / m := Nat.cast_div_le
theorem clt_fl (n : ℕ) {m : ℕ} (hm : 0 < m) : (n : ℝ) / m < ((n / m : ℕ) : ℝ) + 1 := by
  rw [div_lt_iff₀ (by exact_mod_cast hm)]
  have := Nat.lt_div_mul_add (a := n) hm
  exact_mod_cast (by linarith [Nat.lt_div_mul_add (a := n) hm] : n < (n / m + 1) * m)

theorem Acc.val_add (S : Acc) (W v : ℕ) (neg : Bool) (d : ℕ) {ε : ℝ} (hε : ε ∈ Set.Icc (-1 : ℝ) 1) :
    S.val ε + W * (v + sgn neg d * ε) / 2 ^ 24 ≤ (S.add W v neg d).val ε := by
  have h1 := clt_fl (W * v) (m := 16777216) (by norm_num)
  have h2 := clt_fl (W * d) (m := 16777216) (by norm_num)
  have h3 := cfl_le (W * d) 16777216
  push_cast at h1 h2 h3
  obtain ⟨e1, e2⟩ := hε
  set D : ℝ := ((W * d / 16777216 : ℕ) : ℝ)
  have k1 : |((W : ℝ) * d / 16777216 - D) * ε| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one₀ (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) (abs_le.2 ⟨e1, e2⟩)
  obtain ⟨k2, k3⟩ := abs_le.1 k1
  cases neg <;> simp only [Acc.add, Acc.val, sgn, if_true, if_false, Bool.false_eq_true] <;> push_cast <;> change _ ≤ _ <;> norm_num <;> nlinarith

theorem Acc.val_sub (S : Acc) (W v : ℕ) (neg : Bool) (d : ℕ) (hd : d ≤ v) {ε : ℝ} (hε : ε ∈ Set.Icc (-1 : ℝ) 1) :
    (S.sub W v neg d).val ε ≤ S.val ε + W * (v + sgn neg d * ε) / 2 ^ 24 := by
  obtain ⟨e1, e2⟩ := hε
  have h1 := cfl_le (W * v) 16777216
  have h2 := clt_fl (W * d) (m := 16777216) (by norm_num)
  have h3 := cfl_le (W * d) 16777216
  push_cast at h1 h2 h3
  have hdv : (W : ℝ) * d ≤ W * v := by exact_mod_cast Nat.mul_le_mul_left W hd
  have h0 : (0 : ℝ) ≤ W * d := by positivity
  rcases Nat.eq_zero_or_pos (W * v / 16777216) with h | h
  · have h' : W * d / 16777216 = 0 := Nat.eq_zero_of_le_zero (h ▸ Nat.div_le_div_right (Nat.mul_le_mul_left W hd))
    cases neg <;> simp only [Acc.sub, Acc.val, sgn, if_true, if_false, Bool.false_eq_true, h, h'] <;> push_cast <;> norm_num <;> nlinarith
  · have h4 : ((W * v / 16777216 - 1 : ℕ) : ℝ) = ((W * v / 16777216 : ℕ) : ℝ) - 1 := by push_cast [Nat.cast_sub (Nat.succ_le_of_lt h)]; ring
    set D : ℝ := ((W * d / 16777216 : ℕ) : ℝ)
    have k1 : |((W : ℝ) * d / 16777216 - D) * ε| ≤ 1 := by
      rw [abs_mul]; exact mul_le_one₀ (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) (abs_le.2 ⟨e1, e2⟩)
    obtain ⟨k2, k3⟩ := abs_le.1 k1
    cases neg <;> simp only [Acc.sub, Acc.val, sgn, if_true, if_false, Bool.false_eq_true] <;> push_cast [h4] <;> norm_num <;> nlinarith

theorem Acc.val_cnt (S : Acc) (c : ℕ) (ε : ℝ) : (⟨S.A, S.p, S.m, c⟩ : Acc).val ε = S.val ε := rfl

/-! ### Affine bounds under the integral -/
section Aff
variable {B : Set PQ} {u : PQ → ℝ} {c : PQ} {dc : ℕ} {S : Set PQ} {φ : PQ → PQ}

theorem exists_mom {m a δ : ℝ} (hm : 0 < m) (h : |a| ≤ δ * m) : ∃ e, |e| ≤ δ ∧ a = e * m :=
  ⟨a / m, by rwa [abs_div, abs_of_pos hm, div_le_iff₀ hm], by field_simp⟩

theorem int_aff (iu : IntegrableOn u B) (i1 : IntegrableOn (fun y => u y * ((φ y).1 - c.1)) B) (i2 : IntegrableOn (fun y => u y * ((φ y).2 - c.2)) B) (k g₁ g₂ : ℝ) :
    IntegrableOn (fun y => u y * (k + g₁ * ((φ y).1 - c.1) + g₂ * ((φ y).2 - c.2))) B ∧
    ∫ y in B, u y * (k + g₁ * ((φ y).1 - c.1) + g₂ * ((φ y).2 - c.2)) = k * (∫ y in B, u y) + g₁ * (∫ y in B, u y * ((φ y).1 - c.1)) + g₂ * ∫ y in B, u y * ((φ y).2 - c.2) := by
  have e : (fun y => u y * (k + g₁ * ((φ y).1 - c.1) + g₂ * ((φ y).2 - c.2))) = fun y => k * u y + g₁ * (u y * ((φ y).1 - c.1)) + g₂ * (u y * ((φ y).2 - c.2)) := by
    ext y; ring
  rw [e]
  have j1 := iu.const_mul k
  have j2 := i1.const_mul g₁
  have j3 := i2.const_mul g₂
  refine ⟨(j1.add j2).add j3, ?_⟩
  rw [show (∫ y in B, k * u y + g₁ * (u y * ((φ y).1 - c.1)) + g₂ * (u y * ((φ y).2 - c.2))) = (∫ y in B, k * u y + g₁ * (u y * ((φ y).1 - c.1))) + ∫ y in B, g₂ * (u y * ((φ y).2 - c.2)) from integral_add (j1.add j2) j3,
    show (∫ y in B, k * u y + g₁ * (u y * ((φ y).1 - c.1))) = (∫ y in B, k * u y) + ∫ y in B, g₁ * (u y * ((φ y).1 - c.1)) from integral_add j1 j2, integral_const_mul, integral_const_mul, integral_const_mul]

theorem affUp_int (mB : MeasurableSet B) (hS : ∀ y ∈ B, φ y ∈ S) (h0 : ∀ y ∈ B, 0 ≤ u y) (iu : IntegrableOn u B)
    (i1 : IntegrableOn (fun y => u y * ((φ y).1 - c.1)) B) (i2 : IntegrableOn (fun y => u y * ((φ y).2 - c.2)) B) (hm : 0 < ∫ y in B, u y)
    (m1 : |∫ y in B, u y * ((φ y).1 - c.1)| ≤ (dc : ℝ) / 2 ^ 25 * ∫ y in B, u y) (m2 : |∫ y in B, u y * ((φ y).2 - c.2)| ≤ (dc : ℝ) / 2 ^ 25 * ∫ y in B, u y)
    {F : ℝ → PQ → ℝ} {v d : ℝ} (h : AffUp S c dc F v d) {ε : ℝ} (hε : ε ∈ Set.Icc (-1 : ℝ) 1) (iF : IntegrableOn (fun y => u y * F ε (φ y)) B) :
    ∫ y in B, u y * F ε (φ y) ≤ (∫ y in B, u y) * (v + d * ε) := by
  obtain ⟨k, t, g₁, g₂, a1, a2⟩ := h
  obtain ⟨e₁, b1, c1⟩ := exists_mom hm m1
  obtain ⟨e₂, b2, c2⟩ := exists_mom hm m2
  have a2 := a2 e₁ e₂ b1 b2
  obtain ⟨j, e⟩ := int_aff iu i1 i2 (k + t * ε) g₁ g₂
  have := setIntegral_mono_on iF j mB fun y hy => mul_le_mul_of_nonneg_left (a1 ε hε _ (hS y hy)) (h0 y hy)
  rw [e, c1, c2] at this
  refine this.trans ?_
  have q : t * ε ≤ d * ε + |t - d| := by
    have := (le_abs_self ((t - d) * ε)).trans_eq (abs_mul _ _)
    have := mul_le_of_le_one_right (abs_nonneg (t - d)) (abs_le.2 hε)
    linarith
  have := mul_le_mul_of_nonneg_left (show k + t * ε + g₁ * e₁ + g₂ * e₂ ≤ v + d * ε by linarith) hm.le
  linarith

theorem affLo_int (mB : MeasurableSet B) (hS : ∀ y ∈ B, φ y ∈ S) (h0 : ∀ y ∈ B, 0 ≤ u y) (iu : IntegrableOn u B)
    (i1 : IntegrableOn (fun y => u y * ((φ y).1 - c.1)) B) (i2 : IntegrableOn (fun y => u y * ((φ y).2 - c.2)) B) (hm : 0 < ∫ y in B, u y)
    (m1 : |∫ y in B, u y * ((φ y).1 - c.1)| ≤ (dc : ℝ) / 2 ^ 25 * ∫ y in B, u y) (m2 : |∫ y in B, u y * ((φ y).2 - c.2)| ≤ (dc : ℝ) / 2 ^ 25 * ∫ y in B, u y)
    {F : ℝ → PQ → ℝ} {v d : ℝ} (h : AffLo S c dc F v d) {ε : ℝ} (hε : ε ∈ Set.Icc (-1 : ℝ) 1) (iF : IntegrableOn (fun y => u y * F ε (φ y)) B) :
    (∫ y in B, u y) * (v + d * ε) ≤ ∫ y in B, u y * F ε (φ y) := by
  have h' : AffUp S c dc (fun ε y => -F ε y) (-v) (-d) := by
    obtain ⟨k, t, g₁, g₂, a1, a2⟩ := h
    refine ⟨-k, -t, -g₁, -g₂, fun ε hε p hp => by linarith [a1 ε hε p hp], fun e₁ e₂ b1 b2 => ?_⟩
    have := a2 e₁ e₂ b1 b2
    rw [show -t - -d = -(t - d) by ring, abs_neg]; linarith
  have := affUp_int mB hS h0 iu i1 i2 hm m1 m2 h' hε (by have := iF.neg; simp only [mul_neg]; exact this)
  simp only [mul_neg, integral_neg] at this
  linarith
end Aff

/-! ### Splitting boxes -/
theorem int_LW_l {l₀ l₁ l₂ w₀ w₁ : ℝ} (h1 : l₀ ≤ l₁) (h2 : l₁ ≤ l₂) {f : PQ → ℝ} (hf : IntegrableOn f (LW l₀ l₂ w₀ w₁)) :
    ∫ y in LW l₀ l₂ w₀ w₁, f y = (∫ y in LW l₀ l₁ w₀ w₁, f y) + ∫ y in LW l₁ l₂ w₀ w₁, f y := by
  have e : LW l₀ l₂ w₀ w₁ = LW l₀ l₁ w₀ w₁ ∪ LW l₁ l₂ w₀ w₁ := by
    ext y; rw [Set.mem_union]; simp only [LW, Set.mem_ofPred_eq, ← or_and_right]
    rw [← Set.mem_union, Set.Ico_union_Ico_eq_Ico h1 h2]
  rw [e] at hf ⊢
  refine setIntegral_union (Set.disjoint_left.2 fun y a b => ?_) (measurableSet_LW _ _ _ _) (hf.mono_set Set.subset_union_left) (hf.mono_set Set.subset_union_right)
  exact absurd (a.1.2.trans_le b.1.1) (lt_irrefl _)
theorem int_LW_w {l₀ l₁ w₀ w₁ w₂ : ℝ} (h0 : 0 ≤ l₀) (h1 : w₀ ≤ w₁) (h2 : w₁ ≤ w₂) {f : PQ → ℝ} (hf : IntegrableOn f (LW l₀ l₁ w₀ w₂)) :
    ∫ y in LW l₀ l₁ w₀ w₂, f y = (∫ y in LW l₀ l₁ w₀ w₁, f y) + ∫ y in LW l₀ l₁ w₁ w₂, f y := by
  have e : LW l₀ l₁ w₀ w₂ = LW l₀ l₁ w₀ w₁ ∪ LW l₀ l₁ w₁ w₂ := by
    ext y
    simp only [LW, Set.mem_ofPred_eq, Set.mem_union, ← and_or_left]
    refine and_congr_right fun h => ?_
    have := h0.trans h.1
    rw [← Set.mem_union, Set.Ico_union_Ico_eq_Ico (by gcongr) (by gcongr)]
  rw [e] at hf ⊢
  refine setIntegral_union (Set.disjoint_left.2 fun y a b => ?_) (measurableSet_LW _ _ _ _) (hf.mono_set Set.subset_union_left) (hf.mono_set Set.subset_union_right)
  exact absurd (a.2.2.trans_le b.2.1) (lt_irrefl _)

theorem LW_mono {l₀ l₁ w₀ w₁ l₀' l₁' w₀' w₁' : ℝ} (h0 : 0 ≤ l₀') (a : l₀' ≤ l₀) (b : l₁ ≤ l₁') (c : w₀' ≤ w₀) (d : w₁ ≤ w₁') : LW l₀ l₁ w₀ w₁ ⊆ LW l₀' l₁' w₀' w₁' :=
  fun y h => by
    have hy : 0 ≤ y.1 := h0.trans (a.trans h.1.1)
    exact ⟨⟨a.trans h.1.1, h.1.2.trans_le b⟩, (mul_le_mul_of_nonneg_left c hy).trans h.2.1, h.2.2.trans_le (mul_le_mul_of_nonneg_left d hy)⟩

/-- a row of boxes in `λ` -/
theorem int_sum_l (a : ℕ → ℝ) (ha : Monotone a) {w₀ w₁ : ℝ} {f : PQ → ℝ} (n : ℕ) (h0 : 0 ≤ a 0) (hf : IntegrableOn f (LW (a 0) (a n) w₀ w₁)) :
    ∑ j ∈ range n, ∫ y in LW (a j) (a (j + 1)) w₀ w₁, f y = ∫ y in LW (a 0) (a n) w₀ w₁, f y := by
  induction n with
  | zero => simp [LW]
  | succ n ih =>
    rw [sum_range_succ, int_LW_l (ha (Nat.zero_le n)) (ha n.le_succ) hf, ih (hf.mono_set (LW_mono h0 le_rfl (ha n.le_succ) le_rfl le_rfl))]
theorem int_sum_w (a : ℕ → ℝ) (ha : Monotone a) {l₀ l₁ : ℝ} (hl : 0 ≤ l₀) {f : PQ → ℝ} (n : ℕ) (hf : IntegrableOn f (LW l₀ l₁ (a 0) (a n))) :
    ∑ j ∈ range n, ∫ y in LW l₀ l₁ (a j) (a (j + 1)), f y = ∫ y in LW l₀ l₁ (a 0) (a n), f y := by
  induction n with
  | zero => simp [LW]
  | succ n ih =>
    rw [sum_range_succ, int_LW_w hl (ha (Nat.zero_le n)) (ha n.le_succ) hf, ih (hf.mono_set (LW_mono hl le_rfl le_rfl le_rfl (ha n.le_succ)))]

/-! ### The boxes of the trees -/
/-- left end of column `j` -/
def lc (s k j : ℕ) : ℝ := 1 - 9 / 64 / 2 ^ s + 9 / 256 / 2 ^ (s + k) * j
theorem lc_eq {s k : ℕ} (h : s + k ≤ Dm) (j : ℕ) : ((bA + 9 * colJ s k j : ℕ) : ℝ) / 2 ^ (8 + Dm) = lc s k j := by
  have h1 : 4 * 2 ^ (Dm - s) ≤ 4 * 2 ^ Dm := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
  have e1 : ((2 : ℝ) ^ (Dm - s)) = 2 ^ Dm / 2 ^ s := by rw [pow_sub₀ _ two_ne_zero (by omega)]; rfl
  have e2 : ((2 : ℝ) ^ (Dm - s - k)) = 2 ^ Dm / 2 ^ (s + k) := by rw [Nat.sub_sub, pow_sub₀ _ two_ne_zero h]; rfl
  unfold colJ bA lc
  push_cast [Nat.cast_sub h1]
  rw [e1, e2, pow_add 2 8 Dm]
  have := (pow_pos (two_pos (α := ℝ)) Dm).ne'
  field_simp; ring
theorem lc_mono (s k : ℕ) : Monotone (lc s k) := fun a b h => by
  unfold lc; have : (a : ℝ) ≤ b := by exact_mod_cast h
  gcongr
theorem lc_succ (s k j : ℕ) : lc s (k + 1) (2 * j) = lc s k j := by
  unfold lc; push_cast; rw [← add_assoc, pow_succ]; field_simp
def wc (k i : ℕ) : ℝ := i / (48 * 2 ^ k)
theorem wc_mono (k : ℕ) : Monotone (wc k) := fun a b h => by
  unfold wc; have : (a : ℝ) ≤ b := by exact_mod_cast h
  gcongr
theorem wc_succ (k i : ℕ) : wc (k + 1) (2 * i) = wc k i := by unfold wc; push_cast; rw [pow_succ]; field_simp
theorem lc_nn (s k j : ℕ) : 0 ≤ lc s k j := by
  have : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
  have h : 9 / 64 / 2 ^ s ≤ (9 / 64 : ℝ) := div_le_self (by norm_num) this
  have : 0 ≤ 9 / 256 / 2 ^ (s + k) * (j : ℝ) := by positivity
  unfold lc; linarith
theorem bx_eq_c {s k : ℕ} (h : s + k ≤ Dm) (i j : ℕ) : bx s k i j = LW (lc s k j) (lc s k (j + 1)) (wc k i) (wc k (i + 1)) := by
  unfold bx; rw [lc_eq h, lc_eq h]; unfold wc; push_cast; rfl
theorem bxM_eq_c (k i : ℕ) : bxM k i = LW (1 - 9 / 64) 1 (wc k i) (wc k (i + 1)) := by unfold bxM wc; push_cast; rfl

theorem bx_split {s k : ℕ} (h : s + (k + 1) ≤ Dm) (i j : ℕ) {f : PQ → ℝ} (hf : IntegrableOn f (bx s k i j)) :
    ∫ y in bx s k i j, f y = (∫ y in bx s (k + 1) (2 * i) (2 * j), f y) + (∫ y in bx s (k + 1) (2 * i) (2 * j + 1), f y) +
      (∫ y in bx s (k + 1) (2 * i + 1) (2 * j), f y) + ∫ y in bx s (k + 1) (2 * i + 1) (2 * j + 1), f y := by
  rw [bx_eq_c (by omega)] at hf ⊢
  simp only [bx_eq_c h]
  have e1 := lc_succ s k j; have e2 := lc_succ s k (j + 1); have e3 := wc_succ k i; have e4 := wc_succ k (i + 1)
  rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring] at e2; rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring] at e4
  rw [← e1, ← e2, ← e3, ← e4] at hf ⊢
  have a1 := lc_mono s (k + 1) (Nat.le_succ (2 * j)); have a2 := lc_mono s (k + 1) (Nat.le_succ (2 * j + 1))
  have b1 := wc_mono (k + 1) (Nat.le_succ (2 * i)); have b2 := wc_mono (k + 1) (Nat.le_succ (2 * i + 1))
  have n0 := lc_nn s (k + 1) (2 * j)
  rw [int_LW_w n0 b1 b2 hf, int_LW_l a1 a2 (hf.mono_set (LW_mono n0 le_rfl le_rfl le_rfl b2)), int_LW_l a1 a2 (hf.mono_set (LW_mono n0 le_rfl le_rfl b1 le_rfl))]
  ring
theorem bxM_split (k i : ℕ) {f : PQ → ℝ} (hf : IntegrableOn f (bxM k i)) :
    ∫ y in bxM k i, f y = (∫ y in bxM (k + 1) (2 * i), f y) + ∫ y in bxM (k + 1) (2 * i + 1), f y := by
  simp only [bxM_eq_c] at hf ⊢
  have e3 := wc_succ k i; have e4 := wc_succ k (i + 1)
  rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring] at e4
  rw [← e3, ← e4] at hf ⊢
  exact int_LW_w (by norm_num) (wc_mono (k + 1) (Nat.le_succ (2 * i))) (wc_mono (k + 1) (Nat.le_succ (2 * i + 1))) hf

/-- the strip -/
def SB (s : ℕ) : Set PQ := LW (1 - 9 / 64 / 2 ^ s) 1 0 (1 / 3)
theorem SB_zero : SB 0 = HB := by unfold SB HB; norm_num
theorem lc_z (s : ℕ) : lc s 0 0 = 1 - 9 / 64 / 2 ^ s := by unfold lc; simp
theorem lc_4 (s : ℕ) : lc s 0 4 = 1 := by unfold lc; push_cast; rw [add_zero]; field_simp; ring
theorem wc_z : wc 0 0 = 0 := by simp [wc]
theorem wc_16 : wc 0 16 = 1 / 3 := by norm_num [wc]
theorem SB_sub (s : ℕ) : SB s ⊆ HB := by
  have : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
  have h : 9 / 64 / 2 ^ s ≤ (9 / 64 : ℝ) := div_le_self (by norm_num) this
  exact LW_mono (by norm_num) (by linarith) le_rfl le_rfl le_rfl
theorem roots_int {s : ℕ} (hs : s ≤ Dm) {f : PQ → ℝ} (hf : IntegrableOn f HB) :
    ∑ i ∈ range 16, ∑ j ∈ range 4, ∫ y in bx s 0 i j, f y = ∫ y in SB s, f y := by
  have hf := hf.mono_set (SB_sub s)
  simp only [bx_eq_c (k := 0) (by omega : s + 0 ≤ Dm)]
  have n0 := lc_nn s 0 0
  have e : SB s = LW (lc s 0 0) (lc s 0 4) (wc 0 0) (wc 0 16) := by rw [lc_z, lc_4, wc_z, wc_16, SB]
  rw [e] at hf ⊢
  rw [← int_sum_w (wc 0) (wc_mono 0) n0 16 hf]
  refine sum_congr rfl fun i hi => int_sum_l (lc s 0) (lc_mono s 0) 4 n0 (hf.mono_set (LW_mono n0 le_rfl le_rfl (wc_mono 0 (Nat.zero_le _)) (wc_mono 0 ?_)))
  have := mem_range.1 hi; omega
theorem bx_sub_HB {s k i j : ℕ} (h : s + k ≤ Dm) (hi : i < 16 * 2 ^ k) (hj : j < 4 * 2 ^ k) : bx s k i j ⊆ HB := by
  rw [bx_eq_c h]
  refine Set.Subset.trans (LW_mono (l₀' := lc s 0 0) (l₁' := 1) (w₀' := 0) (w₁' := 1 / 3) (lc_nn _ _ _) ?_ ?_ ?_ ?_) (by rw [lc_z]; exact SB_sub s)
  · unfold lc; simp; positivity
  · have : ((j + 1 : ℕ) : ℝ) ≤ 4 * 2 ^ k := by exact_mod_cast hj
    unfold lc
    have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 9 / 256 / 2 ^ (s + k) by positivity)
    have e : 9 / 256 / 2 ^ (s + k) * (4 * 2 ^ k) = (9 / 64 / 2 ^ s : ℝ) := by rw [pow_add]; field_simp; norm_num
    linarith
  · unfold wc; positivity
  · have : ((i + 1 : ℕ) : ℝ) ≤ 16 * 2 ^ k := by exact_mod_cast hi
    unfold wc; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
theorem bxM_sub_HB {k i : ℕ} (hi : i < 16 * 2 ^ k) : bxM k i ⊆ HB := by
  rw [bxM_eq_c]
  refine LW_mono (by norm_num) le_rfl le_rfl ?_ ?_
  · unfold wc; positivity
  · have : ((i + 1 : ℕ) : ℝ) ≤ 16 * 2 ^ k := by exact_mod_cast hi
    unfold wc; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
theorem rootsM_int {f : PQ → ℝ} (hf : IntegrableOn f HB) : ∑ i ∈ range 16, ∫ y in bxM 0 i, f y = ∫ y in HB, f y := by
  simp only [bxM_eq_c]
  have e : HB = LW (1 - 9 / 64) 1 (wc 0 0) (wc 0 16) := by rw [wc_z, wc_16, HB]
  rw [e] at hf ⊢
  exact int_sum_w (wc 0) (wc_mono 0) (by norm_num) 16 hf
end
end SigmaFifteen.One
