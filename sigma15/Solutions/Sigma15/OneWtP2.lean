import Solutions.Sigma15.OneWtP1
/-!
# Weights, part 2: the integrals over boxes are exactly what the recursions compute
-/
set_option autoImplicit false
open MeasureTheory SigmaFourteen Finset
namespace SigmaFifteen.One
open SigmaFifteen SigmaFifteen.OneArc
noncomputable section

/-- units of the exact weights -/
def k0 : ℝ := 2 ^ 20 * (2 * (2 ^ (8 + Dm)) ^ 2 * (48 * 2 ^ Dm))
def k1 : ℝ := 2 ^ 20 * (3 * (2 ^ (8 + Dm)) ^ 3 * (48 * 2 ^ Dm))
def k2 : ℝ := 2 ^ 20 * (3 * (2 ^ (8 + Dm)) ^ 3 * (2 * (48 * 2 ^ Dm) ^ 2))
def k3 : ℝ := k0 * (2 * (48 * 2 ^ Dm))
theorem k0_pos : 0 < k0 := by unfold k0; positivity
theorem k1_pos : 0 < k1 := by unfold k1; positivity
theorem k2_pos : 0 < k2 := by unfold k2; positivity
theorem k3_pos : 0 < k3 := by have := k0_pos; unfold k3; positivity

/-- the weight `w` is exact -/
structure HasW (S : Set PQ) (u : PQ → ℝ) (w : Wt) : Prop where
  W : ∫ y in S, u y = w.W / k0
  M1 : ∫ y in S, u y * y.1 = w.M1 / k1
  M2 : ∫ y in S, u y * y.2 = w.M2 / k2
structure HasM (S : Set PQ) (u : PQ → ℝ) (w : Wm) : Prop where
  a : ∫ y in S, u y = w.a / k0
  aw : ∫ y in S, u y * (y.2 / y.1) = w.aw / k3

theorem meas_Rc (i j z z' : ℕ) : MeasurableSet (Rc i j z z') := measurableSet_LW _ _ _ _
theorem Rc_fin (i j z z' : ℕ) : volume (Rc i j z z') < ⊤ := by
  refine (measure_mono (t := Set.Icc ((0 : ℝ), (0 : ℝ)) (gl (j + z'), gl (j + z') * gw (i + z))) fun y h => ?_).trans_lt isCompact_Icc.measure_lt_top
  obtain ⟨p, a, b, c, d⟩ := mem_Rc h
  have q := h.2
  exact ⟨⟨p.le, (mul_nonneg p.le (gw_nonneg i)).trans q.1⟩, ⟨b.le, q.2.le.trans (mul_le_mul_of_nonneg_right b.le (gw_nonneg _))⟩⟩
theorem int_Rc {i j z z' : ℕ} {f : PQ → ℝ} (hf : Measurable f) {C : ℝ} (h : ∀ y ∈ Rc i j z z', |f y| ≤ C) : IntegrableOn f (Rc i j z z') :=
  Measure.integrableOn_of_bounded (Rc_fin _ _ _ _).ne hf.aestronglyMeasurable ((ae_restrict_iff' (meas_Rc _ _ _ _)).2 (Filter.Eventually.of_forall h))

/-- the four functions that are integrated -/
inductive IsG : (PQ → ℝ) → Prop
  | one : IsG fun _ => 1
  | fst : IsG fun y => y.1
  | snd : IsG fun y => y.2
  | quo : IsG fun y => y.2 / y.1
theorem IsG.bd {g : PQ → ℝ} (hg : IsG g) (i j z z' : ℕ) : Measurable g ∧ ∃ C, 0 ≤ C ∧ ∀ y ∈ Rc i j z z', |g y| ≤ C := by
  have h0 := gl_pos (j + z'); have h1 := gw_nonneg (i + z)
  cases hg
  · exact ⟨measurable_const, 1, by norm_num, fun y _ => by simp⟩
  · refine ⟨measurable_fst, _, h0.le, fun y h => ?_⟩
    obtain ⟨p, a, b, c, d⟩ := mem_Rc h
    rw [abs_of_pos p]; exact b.le
  · refine ⟨measurable_snd, _, mul_nonneg h0.le h1, fun y h => ?_⟩
    obtain ⟨p, a, b, c, d⟩ := mem_Rc h
    rw [abs_of_nonneg ((mul_nonneg p.le (gw_nonneg i)).trans h.2.1)]
    exact h.2.2.le.trans (mul_le_mul_of_nonneg_right b.le h1)
  · refine ⟨measurable_snd.div measurable_fst, _, h1, fun y h => ?_⟩
    obtain ⟨p, a, b, c, d⟩ := mem_Rc h
    rw [abs_of_nonneg ((gw_nonneg i).trans c)]; exact d.le
theorem int_uG {u g : PQ → ℝ} (hu : Dens u) (hg : IsG g) (i j z z' : ℕ) : IntegrableOn (fun y => u y * g y) (Rc i j z z') := by
  obtain ⟨m, C, h0, h⟩ := hg.bd i j z z'
  refine int_Rc (hu.meas.mul m) (C := C) fun y hy => ?_
  rw [abs_mul, abs_of_nonneg (hu.nn y)]
  exact (mul_le_mul (hu.le y) (h y hy) (abs_nonneg _) zero_le_one).trans (one_mul C).le
theorem int_u {u : PQ → ℝ} (hu : Dens u) (i j z z' : ℕ) : IntegrableOn u (Rc i j z z') := by simpa using int_uG hu .one i j z z'

/-! ### Splitting -/
theorem split_i {f : PQ → ℝ} (i j z₁ z₂ z' : ℕ) (hf : IntegrableOn f (Rc i j (z₁ + z₂) z')) :
    ∫ y in Rc i j (z₁ + z₂) z', f y = (∫ y in Rc i j z₁ z', f y) + ∫ y in Rc (i + z₁) j z₂ z', f y := by
  have e : Rc i j (z₁ + z₂) z' = Rc i j z₁ z' ∪ Rc (i + z₁) j z₂ z' := by
    ext y; unfold Rc LW; rw [← add_assoc]
    constructor
    · rintro ⟨a, b, c⟩
      rcases lt_or_ge y.2 (y.1 * gw (i + z₁)) with h | h
      · exact .inl ⟨a, b, h⟩
      · exact .inr ⟨a, h, c⟩
    · have m1 := gw_mono (Nat.le_add_right i z₁); have m2 := gw_mono (Nat.le_add_right (i + z₁) z₂)
      rintro (⟨a, b, c⟩ | ⟨a, b, c⟩) <;> have p := ((gl_pos j).trans_le a.1).le
      · exact ⟨a, b, c.trans_le (mul_le_mul_of_nonneg_left m2 p)⟩
      · exact ⟨a, (mul_le_mul_of_nonneg_left m1 p).trans b, c⟩
  rw [e] at hf ⊢
  refine setIntegral_union (Set.disjoint_left.2 fun y h h' => ?_) (meas_Rc _ _ _ _) (hf.mono_set Set.subset_union_left) (hf.mono_set Set.subset_union_right)
  exact absurd h.2.2 (not_lt.2 h'.2.1)
theorem split_j {f : PQ → ℝ} (i j z z₁ z₂ : ℕ) (hf : IntegrableOn f (Rc i j z (z₁ + z₂))) :
    ∫ y in Rc i j z (z₁ + z₂), f y = (∫ y in Rc i j z z₁, f y) + ∫ y in Rc i (j + z₁) z z₂, f y := by
  have e : Rc i j z (z₁ + z₂) = Rc i j z z₁ ∪ Rc i (j + z₁) z z₂ := by
    ext y; unfold Rc LW; rw [← add_assoc]
    constructor
    · rintro ⟨a, b⟩
      rcases lt_or_ge y.1 (gl (j + z₁)) with h | h
      · exact .inl ⟨⟨a.1, h⟩, b⟩
      · exact .inr ⟨⟨h, a.2⟩, b⟩
    · have m1 := gl_mono (Nat.le_add_right j z₁); have m2 := gl_mono (Nat.le_add_right (j + z₁) z₂)
      rintro (⟨a, b⟩ | ⟨a, b⟩)
      · exact ⟨⟨a.1, a.2.trans_le m2⟩, b⟩
      · exact ⟨⟨m1.trans a.1, a.2⟩, b⟩
  rw [e] at hf ⊢
  refine setIntegral_union (Set.disjoint_left.2 fun y h h' => ?_) (meas_Rc _ _ _ _) (hf.mono_set Set.subset_union_left) (hf.mono_set Set.subset_union_right)
  exact absurd h.1.2 (not_lt.2 h'.1.1)

theorem HasW.addi {u : PQ → ℝ} (hu : Dens u) {i j z₁ z₂ z' : ℕ} {a b : Wt} (h : HasW (Rc i j z₁ z') u a) (h' : HasW (Rc (i + z₁) j z₂ z') u b) :
    HasW (Rc i j (z₁ + z₂) z') u (a.add b) := by
  constructor
  · rw [split_i _ _ _ _ _ (int_u hu _ _ _ _), h.W, h'.W, ← add_div]; simp [Wt.add]
  · rw [split_i _ _ _ _ _ (int_uG hu .fst _ _ _ _), h.M1, h'.M1, ← add_div]; simp [Wt.add]
  · rw [split_i _ _ _ _ _ (int_uG hu .snd _ _ _ _), h.M2, h'.M2, ← add_div]; simp [Wt.add]
theorem HasW.addj {u : PQ → ℝ} (hu : Dens u) {i j z z₁ z₂ : ℕ} {a b : Wt} (h : HasW (Rc i j z z₁) u a) (h' : HasW (Rc i (j + z₁) z z₂) u b) :
    HasW (Rc i j z (z₁ + z₂)) u (a.add b) := by
  constructor
  · rw [split_j _ _ _ _ _ (int_u hu _ _ _ _), h.W, h'.W, ← add_div]; simp [Wt.add]
  · rw [split_j _ _ _ _ _ (int_uG hu .fst _ _ _ _), h.M1, h'.M1, ← add_div]; simp [Wt.add]
  · rw [split_j _ _ _ _ _ (int_uG hu .snd _ _ _ _), h.M2, h'.M2, ← add_div]; simp [Wt.add]
theorem HasM.addi {u : PQ → ℝ} (hu : Dens u) {i j z₁ z₂ z' : ℕ} {a b : Wm} (h : HasM (Rc i j z₁ z') u a) (h' : HasM (Rc (i + z₁) j z₂ z') u b) :
    HasM (Rc i j (z₁ + z₂) z') u (a.add b) := by
  constructor
  · rw [split_i _ _ _ _ _ (int_u hu _ _ _ _), h.a, h'.a, ← add_div]; simp [Wm.add]
  · rw [split_i _ _ _ _ _ (int_uG hu .quo _ _ _ _), h.aw, h'.aw, ← add_div]; simp [Wm.add]
theorem HasM.addj {u : PQ → ℝ} (hu : Dens u) {i j z z₁ z₂ : ℕ} {a b : Wm} (h : HasM (Rc i j z z₁) u a) (h' : HasM (Rc i (j + z₁) z z₂) u b) :
    HasM (Rc i j z (z₁ + z₂)) u (a.add b) := by
  constructor
  · rw [split_j _ _ _ _ _ (int_u hu _ _ _ _), h.a, h'.a, ← add_div]; simp [Wm.add]
  · rw [split_j _ _ _ _ _ (int_uG hu .quo _ _ _ _), h.aw, h'.aw, ← add_div]; simp [Wm.add]
/-- four quarters -/
theorem HasW.four {u : PQ → ℝ} (hu : Dens u) {i j z z' : ℕ} {a b c d : Wt} (h1 : HasW (Rc i j z z') u a) (h2 : HasW (Rc i (j + z') z z') u b)
    (h3 : HasW (Rc (i + z) j z z') u c) (h4 : HasW (Rc (i + z) (j + z') z z') u d) : HasW (Rc i j (z + z) (z' + z')) u ((a.add b).add (c.add d)) :=
  (h1.addj hu h2).addi hu (h3.addj hu h4)
theorem HasM.four {u : PQ → ℝ} (hu : Dens u) {i j z z' : ℕ} {a b c d : Wm} (h1 : HasM (Rc i j z z') u a) (h2 : HasM (Rc i (j + z') z z') u b)
    (h3 : HasM (Rc (i + z) j z z') u c) (h4 : HasM (Rc (i + z) (j + z') z z') u d) : HasM (Rc i j (z + z) (z' + z')) u ((a.add b).add (c.add d)) :=
  (h1.addj hu h2).addi hu (h3.addj hu h4)

/-! ### Atoms -/
theorem int_pow (a b : ℝ) : (∫ x in a..b, x) = (b ^ 2 - a ^ 2) / 2 ∧ (∫ x in a..b, x * x) = (b ^ 3 - a ^ 3) / 3 := by
  refine ⟨integral_id, ?_⟩
  have := integral_pow (a := a) (b := b) 2
  simp only [pow_two] at this ⊢; rw [this]; push_cast; ring
theorem gl_diff (j z' : ℕ) : gl j * 2 ^ (8 + Dm) = (bA + 9 * j : ℕ) ∧ gl (j + z') * 2 ^ (8 + Dm) = (bA + 9 * j + 9 * z' : ℕ) := by
  unfold gl; constructor <;> (rw [div_mul_cancel₀ _ (by positivity)]); congr 1; ring
theorem gw_diff (i z : ℕ) : gw i * (48 * 2 ^ Dm) = i ∧ gw (i + z) * (48 * 2 ^ Dm) = i + z := by
  unfold gw; constructor <;> (rw [div_mul_cancel₀ _ (by positivity)]); push_cast; rfl
/-- integrals over a rectangle -/
theorem int_Rc_vals (i j z z' : ℕ) :
    (∫ _ in Rc i j z z', (1 : ℝ)) = (gl (j + z') ^ 2 - gl j ^ 2) / 2 * (gw (i + z) - gw i) ∧
    (∫ y in Rc i j z z', y.1) = (gl (j + z') ^ 3 - gl j ^ 3) / 3 * (gw (i + z) - gw i) ∧
    (∫ y in Rc i j z z', y.2) = (gl (j + z') ^ 3 - gl j ^ 3) / 3 * ((gw (i + z) ^ 2 - gw i ^ 2) / 2) ∧
    (∫ y in Rc i j z z', y.2 / y.1) = (gl (j + z') ^ 2 - gl j ^ 2) / 2 * ((gw (i + z) ^ 2 - gw i ^ 2) / 2) := by
  have h1 := gl_mono (Nat.le_add_right j z'); have h2 := gw_mono (Nat.le_add_right i z)
  have I : ∀ {g : PQ → ℝ}, IsG g → IntegrableOn g (Rc i j z z') := fun hg => by obtain ⟨m, C, -, h⟩ := hg.bd i j z z'; exact int_Rc m h
  unfold Rc at I ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [integral_LW (gl_pos j) h1 h2 (I .one)]; simp only [one_mul, intervalIntegral.integral_const, smul_eq_mul]
    rw [intervalIntegral.integral_const_mul, (int_pow _ _).1]; ring
  · rw [integral_LW (gl_pos j) h1 h2 (I .fst)]; simp only [intervalIntegral.integral_const, smul_eq_mul]
    rw [intervalIntegral.integral_const_mul, (int_pow _ _).2]; ring
  · rw [integral_LW (gl_pos j) h1 h2 (I .snd)]
    have : ∀ lam : ℝ, (∫ w in gw i..gw (i + z), lam * w * lam) = (gw (i + z) ^ 2 - gw i ^ 2) / 2 * (lam * lam) := fun lam => by
      rw [← (int_pow _ _).1, ← intervalIntegral.integral_mul_const]; congr 1; ext w; ring
    simp only [this]
    rw [intervalIntegral.integral_const_mul, (int_pow _ _).2]; ring
  · rw [integral_LW (gl_pos j) h1 h2 (I .quo)]
    have : ∀ lam : ℝ, (∫ w in gw i..gw (i + z), lam * w / lam * lam) = (gw (i + z) ^ 2 - gw i ^ 2) / 2 * lam := fun lam => by
      rw [← (int_pow _ _).1, ← intervalIntegral.integral_mul_const]; congr 1; ext w
      by_cases h : lam = 0
      · simp [h]
      · field_simp
    simp only [this]
    rw [intervalIntegral.integral_const_mul, (int_pow _ _).1]; ring

theorem atom_cast (c i j z z' : ℕ) :
    ((atom c i j z z').W : ℝ) = c * ((bA + 9 * j + 9 * z' : ℕ) ^ 2 - (bA + 9 * j : ℕ) ^ 2 : ℝ) * z ∧
    ((atom c i j z z').M1 : ℝ) = c * ((bA + 9 * j + 9 * z' : ℕ) ^ 3 - (bA + 9 * j : ℕ) ^ 3 : ℝ) * z ∧
    ((atom c i j z z').M2 : ℝ) = c * ((bA + 9 * j + 9 * z' : ℕ) ^ 3 - (bA + 9 * j : ℕ) ^ 3 : ℝ) * ((i + z) ^ 2 - i ^ 2) := by
  unfold atom; simp only [Nat.add_sub_cancel_left]
  refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> ring

theorem int_const {q : ℕ → ℕ → ℕ} {c i j z z' : ℕ} (h : ∀ i', i ≤ i' → i' < i + z → ∀ j', j ≤ j' → j' < j + z' → q i' j' = c) (g : PQ → ℝ) :
    ∫ y in Rc i j z z', den q y * g y = c / 2 ^ 20 * ∫ y in Rc i j z z', g y := by
  rw [← integral_const_mul]
  refine setIntegral_congr_fun (meas_Rc _ _ _ _) fun y hy => ?_
  obtain ⟨a, b, c', d, -⟩ := atom_mem hy
  simp only [den, h _ a b _ c' d]
theorem atom_ok {q : ℕ → ℕ → ℕ} {c i j z z' : ℕ} (h : ∀ i', i ≤ i' → i' < i + z → ∀ j', j ≤ j' → j' < j + z' → q i' j' = c) :
    HasW (Rc i j z z') (den q) (atom c i j z z') := by
  obtain ⟨v0, v1, v2, v3⟩ := int_Rc_vals i j z z'
  obtain ⟨a0, a1, a2⟩ := atom_cast c i j z z'
  obtain ⟨l0, l1⟩ := gl_diff j z'; obtain ⟨g0, g1⟩ := gw_diff i z
  have e : (z : ℝ) = gw (i + z) * (48 * 2 ^ Dm) - gw i * (48 * 2 ^ Dm) := by rw [g0, g1]; ring
  have i0 := int_const h fun _ => 1
  simp only [mul_one] at i0
  constructor
  · rw [i0, v0, a0, ← l0, ← l1, eq_div_iff k0_pos.ne', k0, e]; ring
  · rw [int_const h, v1, a1, ← l0, ← l1, eq_div_iff k1_pos.ne', k1, e]; ring
  · rw [int_const h, v2, a2, ← l0, ← l1, eq_div_iff k2_pos.ne', k2, ← g1, ← g0]; ring
theorem atomM_ok {q : ℕ → ℕ → ℕ} {c i j z z' : ℕ} (h : ∀ i', i ≤ i' → i' < i + z → ∀ j', j ≤ j' → j' < j + z' → q i' j' = c) :
    HasM (Rc i j z z') (den q) ⟨(atom c i j z z').W, (atom c i j z z').W * (2 * i + z)⟩ := by
  obtain ⟨v0, v1, v2, v3⟩ := int_Rc_vals i j z z'
  refine ⟨(atom_ok h).W, ?_⟩
  obtain ⟨a0, a1, a2⟩ := atom_cast c i j z z'
  obtain ⟨l0, l1⟩ := gl_diff j z'; obtain ⟨g0, g1⟩ := gw_diff i z
  have e : (z : ℝ) = gw (i + z) * (48 * 2 ^ Dm) - gw i * (48 * 2 ^ Dm) := by rw [g0, g1]; ring
  rw [int_const h, v3, eq_div_iff k3_pos.ne', k3, k0]; push_cast; rw [a0, ← l0, ← l1, e, ← g0]; ring
theorem atom_zero (i j z z' : ℕ) : atom 0 i j z z' = ⟨0, 0, 0⟩ := by simp [atom]
theorem zero_ok {q : ℕ → ℕ → ℕ} {i j z z' : ℕ} (h : ∀ i', i ≤ i' → i' < i + z → ∀ j', j ≤ j' → j' < j + z' → q i' j' = 0) :
    HasW (Rc i j z z') (den q) ⟨0, 0, 0⟩ := atom_zero i j z z' ▸ atom_ok h

/-! ### The recursions -/
theorem two_pow (d : ℕ) : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
theorem wtS_ok : ∀ (d i j : ℕ), (∀ i', i ≤ i' → i' < i + 2 ^ d → ∀ j', j ≤ j' → j' < j + 2 ^ d → band (32 * (i' / 32)) (32 * (j' / 32)) < 40) →
    HasW (Rc i j (2 ^ d) (2 ^ d)) uD (wtS d i j)
  | 0, i, j, h => by
    have key : ∀ i', i ≤ i' → i' < i + 1 → ∀ j', j ≤ j' → j' < j + 1 → qU i' j' = if band (i + 1) (j + 1) < 36 then 0 else cof cU (max 36 (band i j)) := by
      intro i' a b j' c d
      have h' := h i' a (by simpa using b) j' c (by simpa using d)
      obtain rfl : i' = i := by omega
      obtain rfl : j' = j := by omega
      unfold qU; rw [if_neg (by omega)]
    unfold wtS
    split_ifs with h1
    · exact zero_ok fun i' a b j' c d => by rw [key i' a b j' c d, if_pos h1]
    · exact atom_ok fun i' a b j' c d => by rw [key i' a b j' c d, if_neg h1]
  | d + 1, i, j, h => by
    have aux : ∀ i', i ≤ i' → i' < i + 2 ^ (d + 1) → ∀ j', j ≤ j' → j' < j + 2 ^ (d + 1) →
        band i j ≤ band i' j' ∧ band i' j' ≤ band (i' + 1) (j' + 1) ∧ band (i' + 1) (j' + 1) ≤ band (i + 2 ^ (d + 1)) (j + 2 ^ (d + 1)) ∧ ¬ 40 ≤ band (32 * (i' / 32)) (32 * (j' / 32)) :=
      fun i' a b j' c d => ⟨band_mono a c, band_mono (by omega) (by omega), band_mono (by omega) (by omega), by have := h i' a b j' c d; omega⟩
    unfold wtS; dsimp only
    split_ifs with h1 h2
    · refine zero_ok fun i' a b j' c d => ?_
      obtain ⟨x1, x2, x3, x4⟩ := aux i' a b j' c d
      unfold qU; rw [if_neg x4, if_pos (by omega)]
    · refine atom_ok fun i' a b j' c d => ?_
      obtain ⟨x1, x2, x3, x4⟩ := aux i' a b j' c d
      unfold qU; rw [if_neg x4, if_neg (by omega), show max 36 (band i' j') = band i j by omega]
    · have p := two_pow d
      rw [p]
      refine HasW.four uD_ok (wtS_ok d _ _ ?_) (wtS_ok d _ _ ?_) (wtS_ok d _ _ ?_) (wtS_ok d _ _ ?_) <;>
        (intro i' a b j' c d; exact h i' (by omega) (by omega) j' (by omega) (by omega))
theorem wtU_ok : ∀ (d d' i j : ℕ), d' ≤ d → HasW (Rc (32 * i) (32 * j) (32 * 2 ^ d) (32 * 2 ^ d')) uD (wtU d d' i j)
  | 0, d', i, j, hd => by
    obtain rfl : d' = 0 := by omega
    have aux : ∀ i', 32 * i ≤ i' → i' < 32 * i + 32 → ∀ j', 32 * j ≤ j' → j' < 32 * j + 32 → band (32 * (i' / 32)) (32 * (j' / 32)) = band (32 * i) (32 * j) := by
      intro i' a b j' c d
      rw [show i' / 32 = i by omega, show j' / 32 = j by omega]
    unfold wtU; dsimp only; rw [pow_zero, mul_one]
    split_ifs with h
    · refine atom_ok fun i' a b j' c d => ?_
      unfold qU; rw [aux i' a b j' c d, if_pos h]
    · exact wtS_ok 5 _ _ fun i' a b j' c d => by rw [aux i' a (by simpa using b) j' c (by simpa using d)]; omega
  | d + 1, d', i, j, hd => by
    have aux : ∀ i', 32 * i ≤ i' → i' < 32 * i + 32 * 2 ^ (d + 1) → ∀ j', 32 * j ≤ j' → j' < 32 * j + 32 * 2 ^ d' →
        band (32 * i) (32 * j) ≤ band (32 * (i' / 32)) (32 * (j' / 32)) ∧ band (32 * (i' / 32)) (32 * (j' / 32)) ≤ band i' j' ∧ band i' j' ≤ band (i' + 1) (j' + 1) ∧
          band (i' + 1) (j' + 1) ≤ band (32 * (i + 2 ^ (d + 1))) (32 * (j + 2 ^ d')) :=
      fun i' a b j' c d => ⟨band_mono (by omega) (by omega), band_mono (by omega) (by omega), band_mono (by omega) (by omega), band_mono (by omega) (by omega)⟩
    unfold wtU; dsimp only
    split_ifs with h1 h2 h3
    · refine zero_ok fun i' a b j' c d => ?_
      obtain ⟨x1, x2, x3, x4⟩ := aux i' a b j' c d
      unfold qU; rw [if_neg (by omega), if_pos (by omega)]
    · refine atom_ok fun i' a b j' c d => ?_
      obtain ⟨x1, x2, x3, x4⟩ := aux i' a b j' c d
      unfold qU
      split_ifs with y1 y2
      · rw [show band (32 * (i' / 32)) (32 * (j' / 32)) = band (32 * i) (32 * j) by omega]
      · omega
      · rw [show max 36 (band i' j') = band (32 * i) (32 * j) by omega]
    · subst h3
      have p : 32 * 2 ^ (d + 1) = 32 * 2 ^ d + 32 * 2 ^ d := by ring
      rw [p]
      refine HasW.four uD_ok (wtU_ok d d i j le_rfl) ?_ ?_ ?_
      · rw [← mul_add]; exact wtU_ok d d i _ le_rfl
      · rw [← mul_add]; exact wtU_ok d d _ j le_rfl
      · rw [← mul_add, ← mul_add]; exact wtU_ok d d _ _ le_rfl
    · have p : 32 * 2 ^ (d + 1) = 32 * 2 ^ d + 32 * 2 ^ d := by ring
      rw [p]
      refine HasW.addi uD_ok (wtU_ok d d' i j (by omega)) ?_
      rw [← mul_add]; exact wtU_ok d d' _ j (by omega)

theorem zeroM_ok {q : ℕ → ℕ → ℕ} {i j z z' : ℕ} (h : ∀ i', i ≤ i' → i' < i + z → ∀ j', j ≤ j' → j' < j + z' → q i' j' = 0) :
    HasM (Rc i j z z') (den q) ⟨0, 0⟩ := by have := atomM_ok h; rw [atom_zero] at this; simpa using this
theorem cA_big {b : ℕ} (h : 39 ≤ b) : cof cA b = 0 := by
  unfold cof; rw [if_neg (by omega)]
  exact Nat.le_zero.1 ((cA_antitone (a := 3) (by omega)).trans (by decide))
theorem wtM_ok : ∀ (d i j : ℕ), HasM (Rc i j (2 ^ d) (2 ^ d)) vD (wtM d i j)
  | 0, i, j => by
    have key : ∀ i', i ≤ i' → i' < i + 1 → ∀ j', j ≤ j' → j' < j + 1 → qM i' j' = qM i j := by
      intro i' a b j' c d; rw [show i' = i by omega, show j' = j by omega]
    unfold wtM
    split_ifs with h1
    · exact zeroM_ok fun i' a b j' c d => by rw [key i' a b j' c d, qM, if_pos h1]
    · have := atomM_ok (q := qM) (c := cof cA (band (i + 1) (j + 1))) (i := i) (j := j) (z := 1) (z' := 1) fun i' a b j' c d => by rw [key i' a b j' c d, qM, if_neg h1]
      simpa [vD] using this
  | d + 1, i, j => by
    have aux : ∀ i', i ≤ i' → i' < i + 2 ^ (d + 1) → ∀ j', j ≤ j' → j' < j + 2 ^ (d + 1) →
        band i j ≤ band i' j' ∧ band i' j' ≤ band (i' + 1) (j' + 1) ∧ band (i' + 1) (j' + 1) ≤ band (i + 2 ^ (d + 1)) (j + 2 ^ (d + 1)) :=
      fun i' a b j' c d => ⟨band_mono a c, band_mono (by omega) (by omega), band_mono (by omega) (by omega)⟩
    unfold wtM; dsimp only
    split_ifs with h1 h2
    · refine zeroM_ok fun i' a b j' c d => ?_
      obtain ⟨x1, x2, x3⟩ := aux i' a b j' c d
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
      unfold qM; split_ifs with h
      · rfl
      · exact cA_big (by omega)
    · have := atomM_ok (q := qM) (c := cof cA (band i j)) (i := i) (j := j) (z := 2 ^ (d + 1)) (z' := 2 ^ (d + 1)) fun i' a b j' c d => by
        obtain ⟨x1, x2, x3⟩ := aux i' a b j' c d
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
        unfold qM; rw [if_neg (by omega), show band (i' + 1) (j' + 1) = band i j by omega]
      exact this
    · have p := two_pow d
      rw [p]
      exact HasM.four vD_ok (wtM_ok d _ _) (wtM_ok d _ _) (wtM_ok d _ _) (wtM_ok d _ _)

theorem wtC_ok (e : ℕ) : ∀ (d i j : ℕ), ∫ y in Rc (2 ^ e * i) (2 ^ e * j) (2 ^ (d + e)) (2 ^ (d + e)), tD e y = wtC e d (2 ^ e * i) (2 ^ e * j) / k0
  | 0, i, j => by
    have pe : 0 < 2 ^ e := by positivity
    have key : ∀ i', 2 ^ e * i ≤ i' → i' < 2 ^ e * i + 2 ^ e → ∀ j', 2 ^ e * j ≤ j' → j' < 2 ^ e * j + 2 ^ e → i' / 2 ^ e = i ∧ j' / 2 ^ e = j := by
      intro i' a b j' c d
      exact ⟨Nat.div_eq_of_lt_le (by rwa [mul_comm]) (by rw [add_mul, one_mul, mul_comm]; exact b), Nat.div_eq_of_lt_le (by rwa [mul_comm]) (by rw [add_mul, one_mul, mul_comm]; exact d)⟩
    rw [zero_add]
    unfold wtC; dsimp only
    split_ifs with h
    · have := (zero_ok (q := qC e) (i := 2 ^ e * i) (j := 2 ^ e * j) (z := 2 ^ e) (z' := 2 ^ e) fun i' a b j' c d => by
        obtain ⟨x1, x2⟩ := key i' a b j' c d
        unfold qC; dsimp only; rw [x1, x2, if_pos h]).W
      exact this
    · refine (atom_ok fun i' a b j' c d => ?_).W
      obtain ⟨x1, x2⟩ := key i' a b j' c d
      unfold qC; dsimp only; rw [x1, x2, if_neg h]
  | d + 1, i, j => by
    have pe : 0 < 2 ^ e := by positivity
    have ez : 2 ^ (d + 1 + e) = 2 ^ e * 2 ^ (d + 1) := by ring
    have aux : ∀ i', 2 ^ e * i ≤ i' → i' < 2 ^ e * i + 2 ^ (d + 1 + e) → ∀ j', 2 ^ e * j ≤ j' → j' < 2 ^ e * j + 2 ^ (d + 1 + e) →
        band (2 ^ e * i) (2 ^ e * j) ≤ band (2 ^ e * (i' / 2 ^ e)) (2 ^ e * (j' / 2 ^ e)) ∧
        band (2 ^ e * (i' / 2 ^ e)) (2 ^ e * (j' / 2 ^ e)) ≤ band (2 ^ e * (i' / 2 ^ e) + 2 ^ e) (2 ^ e * (j' / 2 ^ e) + 2 ^ e) ∧
        band (2 ^ e * (i' / 2 ^ e) + 2 ^ e) (2 ^ e * (j' / 2 ^ e) + 2 ^ e) ≤ band (2 ^ e * i + 2 ^ (d + 1 + e)) (2 ^ e * j + 2 ^ (d + 1 + e)) := by
      have F : ∀ x x', 2 ^ e * x ≤ x' → x' < 2 ^ e * x + 2 ^ (d + 1 + e) → 2 ^ e * x ≤ 2 ^ e * (x' / 2 ^ e) ∧ 2 ^ e * (x' / 2 ^ e) + 2 ^ e ≤ 2 ^ e * x + 2 ^ (d + 1 + e) := by
        intro x x' a b
        have u1 : x ≤ x' / 2 ^ e := (Nat.le_div_iff_mul_le pe).2 (by rwa [mul_comm])
        have u2 : x' / 2 ^ e < x + 2 ^ (d + 1) := (Nat.div_lt_iff_lt_mul pe).2 (by rw [ez, ← mul_add] at b; rwa [mul_comm])
        refine ⟨Nat.mul_le_mul_left _ u1, ?_⟩
        rw [ez, ← mul_add, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ u2
      intro i' a b j' c d
      obtain ⟨y1, y2⟩ := F i i' a b; obtain ⟨y3, y4⟩ := F j j' c d
      exact ⟨band_mono y1 y3, band_mono (Nat.le_add_right _ _) (Nat.le_add_right _ _), band_mono y2 y4⟩
    unfold wtC; dsimp only
    split_ifs with h1 h2
    · have := (zero_ok (q := qC e) (i := 2 ^ e * i) (j := 2 ^ e * j) (z := 2 ^ (d + 1 + e)) (z' := 2 ^ (d + 1 + e)) fun i' a b j' c d => by
        obtain ⟨x1, x2, x3⟩ := aux i' a b j' c d
        unfold qC; dsimp only; rw [if_pos (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)]).W
      exact this
    · refine (atom_ok fun i' a b j' c d => ?_).W
      obtain ⟨x1, x2, x3⟩ := aux i' a b j' c d
      unfold qC; dsimp only; rw [if_neg (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega),
        show band (2 ^ e * (i' / 2 ^ e) + 2 ^ e) (2 ^ e * (j' / 2 ^ e) + 2 ^ e) = band (2 ^ e * i) (2 ^ e * j) by omega,
        show band (2 ^ e * (i' / 2 ^ e)) (2 ^ e * (j' / 2 ^ e)) = band (2 ^ e * i) (2 ^ e * j) by omega, min_self]
    · have p : 2 ^ (d + 1 + e) = 2 ^ (d + e) + 2 ^ (d + e) := by ring
      have p' : ∀ x, 2 ^ e * x + 2 ^ (d + e) = 2 ^ e * (x + 2 ^ d) := fun x => by ring
      have I := fun a b c d => int_u (tD_ok e) a b c d
      rw [p, split_i _ _ _ _ _ (I _ _ _ _), split_j _ _ _ _ _ (I _ _ _ _), split_j _ _ _ _ _ (I _ _ _ _), p' i, p' j,
        wtC_ok e d, wtC_ok e d, wtC_ok e d, wtC_ok e d]
      push_cast; ring
end
end SigmaFifteen.One
