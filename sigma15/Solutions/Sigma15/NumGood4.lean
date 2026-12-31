import Solutions.Sigma15.NumSpec
import Solutions.Sigma15.Boxes
/-!
# The integer checker: the tail of an end that is linear on the box
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs Rule

/-! ### The mean of `(w + P x)₊`, `x` uniform in `[-1, 1]` -/
/-- its slope -/
def slp (P w : ℝ) : ℝ := H ((w + P) / (2 * P))
/-- its value: `w` above `P`, `0` below `-P`, `(w + P)² / (4 P)` in between -/
def lawR (P w : ℝ) : ℝ := slp P w * (w + P) - P * slp P w ^ 2

theorem slp_mem (P w : ℝ) : 0 ≤ slp P w ∧ slp P w ≤ 1 := Rule.H_mem _
theorem lawR_cases {P : ℝ} (hP : 0 < P) (w : ℝ) : (w ≤ -P ∧ slp P w = 0 ∧ lawR P w = 0) ∨ (P ≤ w ∧ slp P w = 1 ∧ lawR P w = w) ∨
    (-P ≤ w ∧ w ≤ P ∧ slp P w * (2 * P) = w + P ∧ lawR P w = (w + P) ^ 2 / (4 * P)) := by
  have h2 : (0 : ℝ) < 2 * P := by linarith
  rcases le_total w (-P) with h | h
  · have : slp P w = 0 := max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) h2.le))
    exact Or.inl ⟨h, this, by rw [lawR, this]; ring⟩
  · rcases le_total P w with h' | h'
    · have : slp P w = 1 := by
        rw [slp, H, min_eq_left ((one_le_div h2).2 (by linarith)), max_eq_right zero_le_one]
      exact Or.inr (Or.inl ⟨h', this, by rw [lawR, this]; ring⟩)
    · have : slp P w = (w + P) / (2 * P) := by
        rw [slp, H, min_eq_right ((div_le_one h2).2 (by linarith)), max_eq_right (div_nonneg (by linarith) h2.le)]
      refine Or.inr (Or.inr ⟨h, h', by rw [this]; field_simp, ?_⟩)
      rw [lawR, this]; field_simp; ring
/-- the slope is the best one -/
theorem slp_opt {P : ℝ} (hP : 0 < P) (w : ℝ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : (s - slp P w) * (w + P - 2 * P * slp P w) ≤ 0 := by
  rcases lawR_cases hP w with ⟨h, e, -⟩ | ⟨h, e, -⟩ | ⟨-, -, e, -⟩
  · rw [e]; nlinarith
  · rw [e]; nlinarith
  · rw [show w + P - 2 * P * slp P w = 0 by linarith, mul_zero]
theorem lawR_lower {P : ℝ} (hP : 0 < P) (w h : ℝ) : lawR P w + slp P w * h ≤ lawR P (w + h) := by
  obtain ⟨a, b⟩ := slp_mem P w
  have := slp_opt hP (w + h) a b
  have h2 := mul_nonneg hP.le (sq_nonneg (slp P w - slp P (w + h)))
  unfold lawR; nlinarith
theorem lawR_upper {P : ℝ} (hP : 0 < P) (w h : ℝ) : lawR P (w + h) ≤ lawR P w + slp P w * h + h ^ 2 / (4 * P) ∧
    lawR P (w + h) ≤ lawR P w + slp P w * h + |h| := by
  obtain ⟨a, b⟩ := slp_mem P w
  obtain ⟨a', b'⟩ := slp_mem P (w + h)
  constructor
  · have h1 := slp_opt hP w a' b'
    set d := slp P (w + h) - slp P w with hd
    have h2 : d * h - P * d ^ 2 ≤ h ^ 2 / (4 * P) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg (h - 2 * P * d)]
    have h3 : lawR P (w + h) - lawR P w - slp P w * h = d * (w + P - 2 * P * slp P w) + (d * h - P * d ^ 2) := by
      rw [hd]; unfold lawR; ring
    linarith
  · have h1 := lawR_lower hP (w + h) (-h)
    rw [add_neg_cancel_right] at h1
    have h2 : (slp P (w + h) - slp P w) * h ≤ |h| := (le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (by rw [abs_le]; constructor <;> linarith))
    nlinarith

/-- **The chord in the distance.** -/
theorem lawR_chord {P : ℝ} (hP : 0 < P) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (w₀ w₁ : ℝ) :
    lawR P ((1 - p) * w₀ + p * w₁) ≤ (1 - p) * lawR P w₀ + p * lawR P w₁ ∧
    (1 - p) * lawR P w₀ + p * lawR P w₁ ≤ lawR P ((1 - p) * w₀ + p * w₁) + min (|w₁ - w₀| / 4) ((w₁ - w₀) ^ 2 / (16 * P)) := by
  obtain ⟨p0, p1⟩ := hp
  have q0 : 0 ≤ 1 - p := by linarith
  set w := (1 - p) * w₀ + p * w₁ with hw
  set d := w₁ - w₀ with hd
  have e0 : w₀ = w + -(p * d) := by rw [hw, hd]; ring
  have e1 : w₁ = w + (1 - p) * d := by rw [hw, hd]; ring
  have pq : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  constructor
  · have a0 := mul_le_mul_of_nonneg_left (lawR_lower hP w (-(p * d))) q0
    have a1 := mul_le_mul_of_nonneg_left (lawR_lower hP w ((1 - p) * d)) p0
    rw [← e0] at a0; rw [← e1] at a1
    linarith
  · rw [← min_add_add_left, le_min_iff]
    constructor
    · have a0 := lawR_lower hP w₀ (p * d)
      have a1 := lawR_lower hP w₁ (-((1 - p) * d))
      rw [show w₀ + p * d = w by rw [hw, hd]; ring] at a0
      rw [show w₁ + -((1 - p) * d) = w by rw [hw, hd]; ring] at a1
      have a2 : (slp P w₁ - slp P w₀) * d ≤ |d| := (le_abs_self _).trans (by
        obtain ⟨a, b⟩ := slp_mem P w₀; obtain ⟨a', b'⟩ := slp_mem P w₁
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (by rw [abs_le]; constructor <;> linarith))
      have a3 := mul_le_mul_of_nonneg_left a2 (mul_nonneg p0 q0)
      have a4 := mul_le_mul_of_nonneg_right pq (abs_nonneg d)
      have b0 := mul_le_mul_of_nonneg_left a0 q0
      have b1 := mul_le_mul_of_nonneg_left a1 p0
      linarith
    · have a0 := mul_le_mul_of_nonneg_left (lawR_upper hP w (-(p * d))).1 q0
      have a1 := mul_le_mul_of_nonneg_left (lawR_upper hP w ((1 - p) * d)).1 p0
      rw [← e0] at a0; rw [← e1] at a1
      have a2 : (1 - p) * ((-(p * d)) ^ 2 / (4 * P)) + p * (((1 - p) * d) ^ 2 / (4 * P)) = p * (1 - p) * (d ^ 2 / (4 * P)) := by ring
      have a3 := mul_le_mul_of_nonneg_right pq (by positivity : 0 ≤ d ^ 2 / (4 * P))
      have a4 : 1 / 4 * (d ^ 2 / (4 * P)) = d ^ 2 / (16 * P) := by field_simp; ring
      linarith

/-! ### Means over the box -/
theorem mean_x {P p : ℝ} (hP : 0 < P) (hp : |p| = P) (w : ℝ) : ∫ x, pp (w + p * x) ∂u1 = lawR P w := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp; linarith
  rw [integral_u1, integral_pp hp0]
  have key : (pp (w + P) ^ 2 - pp (w - P) ^ 2) / (4 * P) = lawR P w := by
    rcases lawR_cases hP w with ⟨h, -, e⟩ | ⟨h, -, e⟩ | ⟨h, h', -, e⟩
    · rw [e, pp_of_nonpos (by linarith), pp_of_nonpos (by linarith)]; simp
    · rw [e, pp_of_nonneg (by linarith), pp_of_nonneg (by linarith)]; field_simp; ring
    · rw [e, pp_of_nonneg (by linarith), pp_of_nonpos (by linarith)]; ring
  rcases abs_cases p with ⟨h, -⟩ | ⟨h, -⟩
  · have : p = P := by linarith
    rw [this, ← key, show w + P * 1 = w + P by ring, show w + P * -1 = w - P by ring]; ring
  · have : p = -P := by linarith
    rw [this, ← key, show w + -P * 1 = w - P by ring, show w + -P * -1 = w + P by ring]; field_simp; ring

theorem u1_int {f : ℝ → ℝ} (hf : Continuous f) : Integrable f u1 := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-1 : ℝ) 1) hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C (ae_u1.mono fun x hx => hC x (abs_le.1 hx))
theorem u1_y : ∫ y, y ∂u1 = 0 := by rw [integral_u1]; simp
theorem u1_yy : ∫ y, y ^ 2 ∂u1 = 1 / 3 := by rw [integral_u1]; simp [integral_pow]; norm_num
theorem u1_abs : ∫ y, |y| ∂u1 = 1 / 2 := by
  have e : ∀ y : ℝ, |y| = 2 * pp (0 + 1 * y) - y := fun y => by
    rcases abs_cases y with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h, pp_of_nonneg (by linarith)]; ring
    · rw [h, pp_of_nonpos (by linarith)]; ring
  simp only [e]
  have i1 : Integrable (fun y : ℝ => 2 * pp (0 + 1 * y)) u1 := u1_int ((continuous_pp.comp (by fun_prop : Continuous fun y : ℝ => 0 + 1 * y)).const_mul 2 |> fun h => by simpa using h)
  have i2 : Integrable (fun y : ℝ => y) u1 := u1_int continuous_id
  rw [integral_sub i1 i2, integral_const_mul, mean_x one_pos (by simp), u1_y]
  rcases lawR_cases one_pos (0 : ℝ) with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, -, e⟩
  · linarith
  · linarith
  · rw [e]; norm_num

theorem U_swap (f : ℝ × ℝ → ℝ) : ∫ z, f z.swap ∂U = ∫ z, f z ∂U := by
  unfold U; exact integral_prod_swap f
theorem lin_int (w p q : ℝ) : Integrable (fun z : ℝ × ℝ => pp (w + p * z.1 + q * z.2)) U := by
  refine intU (continuous_pp.comp (by fun_prop)).measurable (C := |w| + |p| + |q|) fun z h1 h2 => ?_
  have a1 : |p * z.1| ≤ |p| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h1
  have a2 : |q * z.2| ≤ |q| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h2
  rw [abs_of_nonneg (pp_nonneg _)]
  exact max_le (by linarith [le_abs_self w, le_abs_self (p * z.1), le_abs_self (q * z.2)]) (by positivity)

/-- the smaller slope adds little -/
theorem mean_xy {P p : ℝ} (hP : 0 < P) (hp : |p| = P) (q w : ℝ) :
    lawR P w ≤ ∫ z, pp (w + p * z.1 + q * z.2) ∂U ∧ ∫ z, pp (w + p * z.1 + q * z.2) ∂U ≤ lawR P w + min (|q| / 2) (q ^ 2 / (12 * P)) := by
  have hi := lin_int w p q
  unfold U at hi ⊢
  have e : ∀ y : ℝ, ∫ x, pp (w + p * x + q * y) ∂u1 = lawR P (w + q * y) := fun y => by
    rw [← mean_x hP hp]; congr 1; ext x; congr 1; ring
  rw [integral_prod_symm _ hi]
  have hj : Integrable (fun y => lawR P (w + q * y)) u1 := by
    have := hi.integral_prod_right
    simpa only [e] using this
  simp only [e]
  have i1 : Integrable (fun y => lawR P w + slp P w * q * y) u1 := u1_int (by fun_prop)
  have m1 : ∫ y, (lawR P w + slp P w * q * y) ∂u1 = lawR P w := by
    rw [integral_add (integrable_const _) (u1_int (by fun_prop)), integral_const_mul, u1_y]; simp
  refine ⟨?_, ?_⟩
  · refine m1.symm.trans_le ?_
    exact integral_mono i1 hj fun y => by have := lawR_lower hP w (q * y); beta_reduce; linarith
  · rw [← min_add_add_left, le_min_iff]
    constructor
    · have : ∫ y, (lawR P w + slp P w * q * y + |q| * |y|) ∂u1 = lawR P w + |q| / 2 := by
        rw [integral_add i1 (u1_int (by fun_prop)), m1, integral_const_mul, u1_abs]; ring
      rw [← this]
      exact integral_mono hj (i1.add (u1_int (by fun_prop))) fun y => by
        have := (lawR_upper hP w (q * y)).2; rw [abs_mul] at this; beta_reduce; linarith
    · have : ∫ y, (lawR P w + slp P w * q * y + q ^ 2 / (4 * P) * y ^ 2) ∂u1 = lawR P w + q ^ 2 / (12 * P) := by
        rw [integral_add i1 (u1_int (by fun_prop)), m1, integral_const_mul, u1_yy]; field_simp; ring
      rw [← this]
      exact integral_mono hj (i1.add (u1_int (by fun_prop))) fun y => by
        have := (lawR_upper hP w (q * y)).1
        have e : (q * y) ^ 2 / (4 * P) = q ^ 2 / (4 * P) * y ^ 2 := by ring
        rw [e] at this; beta_reduce; linarith

/-- **The tail of a linear end** compared with `lawR`: `P` is the larger slope, but at least `1`. -/
theorem mean_law {P p q : ℝ} (hP : 0 < P) (h : max |p| |q| = P ∨ p = 0 ∧ q = 0 ∧ P = 1) (w : ℝ) :
    lawR P w - 1 / 4 ≤ ∫ z, pp (w + p * z.1 + q * z.2) ∂U ∧
      ∫ z, pp (w + p * z.1 + q * z.2) ∂U ≤ lawR P w + min (min |p| |q| / 2) (min |p| |q| ^ 2 / (12 * P)) := by
  rcases h with h | ⟨rfl, rfl, rfl⟩
  · rcases le_total |p| |q| with h1 | h1
    · rw [max_eq_right h1] at h
      obtain ⟨a, b⟩ := mean_xy hP h p w
      have e := U_swap fun z => pp (w + q * z.1 + p * z.2)
      simp only [Prod.fst_swap, Prod.snd_swap] at e
      rw [← e, show (fun z : ℝ × ℝ => pp (w + q * z.2 + p * z.1)) = fun z => pp (w + p * z.1 + q * z.2) from funext fun z => by congr 1; ring] at a b
      rw [min_eq_left h1, sq_abs]; exact ⟨by linarith, b⟩
    · rw [max_eq_left h1] at h
      obtain ⟨a, b⟩ := mean_xy hP h q w
      rw [min_eq_right h1, sq_abs]; exact ⟨by linarith, b⟩
  · simp only [zero_mul, add_zero, integral_const, probReal_univ, one_smul, abs_zero, min_self]
    norm_num
    rcases lawR_cases one_pos w with ⟨h, -, e⟩ | ⟨h, -, e⟩ | ⟨h, h', -, e⟩
    · rw [e, pp_of_nonpos (by linarith)]; norm_num
    · rw [e, pp_of_nonneg (by linarith)]; constructor <;> linarith
    · rw [e]
      rcases le_total 0 w with h0 | h0
      · rw [pp_of_nonneg h0]; constructor <;> nlinarith
      · rw [pp_of_nonpos h0]; constructor <;> nlinarith

/-! ### The integer versions -/
theorem nmin_eq (a b : ℕ) : nmin a b = min a b := by simp only [nmin, sub']; omega
theorem nmax_eq (a b : ℕ) : nmax a b = max a b := by simp only [nmax, sub', add']; omega
theorem le_cdiv (a : ℕ) {b : ℕ} (hb : 0 < b) : (a : ℝ) / b ≤ cdiv a b := by
  simp only [cdiv, add', sub', div']
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  have h1 := Nat.div_add_mod (a + b - 1) b
  have h2 := Nat.mod_lt (a + b - 1) hb
  rw [mul_comm] at h1
  exact_mod_cast (by omega : a ≤ (a + b - 1) / b * b)
theorem cdiv_le (a : ℕ) {b : ℕ} (hb : 0 < b) : cdiv a b ≤ a := by
  simp only [cdiv, add', sub', div']
  rw [Nat.div_le_iff_le_mul_add_pred hb]
  have := Nat.le_mul_of_pos_left a hb
  omega

theorem law_real (x g : ℕ) {P : ℕ} (hP : 0 < P) : (law x g P : ℝ) ≤ lawR P ((x : ℝ) - g) ∧ lawR P ((x : ℝ) - g) ≤ law x g P + 1 := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  simp only [law, add', sub', mul', div']
  cases h1 : Nat.ble (g + P) x
  · have h1 : ¬ g + P ≤ x := fun h => by rw [Nat.ble_eq_true_of_le h] at h1; cases h1
    simp only [cond_false]
    cases h2 : Nat.ble (x + P) g
    · have h2 : ¬ x + P ≤ g := fun h => by rw [Nat.ble_eq_true_of_le h] at h2; cases h2
      simp only [cond_false]
      have a1 : (x : ℝ) - g ≤ P := by have : (x : ℝ) ≤ g + P := by exact_mod_cast (not_le.1 h1).le
                                      linarith
      have a2 : -(P : ℝ) ≤ x - g := by have : (g : ℝ) ≤ x + P := by exact_mod_cast (not_le.1 h2).le
                                       linarith
      have e : lawR P ((x : ℝ) - g) = ((x + P - g) * (x + P - g) : ℕ) / (4 * P : ℕ) := by
        have c : ((x + P - g : ℕ) : ℝ) = x - g + P := by rw [Nat.cast_sub (by omega)]; push_cast; ring
        push_cast; rw [c]
        rcases lawR_cases hP' ((x : ℝ) - g) with ⟨h, -, e⟩ | ⟨h, -, e⟩ | ⟨-, -, -, e⟩
        · rw [e, show (x : ℝ) - g + P = 0 by linarith]; simp
        · rw [e, show (x : ℝ) - g = P by linarith]; field_simp; ring
        · rw [e]; ring
      rw [e]
      refine ⟨Nat.cast_div_le, ?_⟩
      have h4 : 0 < 4 * P := by omega
      rw [div_le_iff₀ (by exact_mod_cast h4)]
      have h5 := Nat.lt_mul_div_succ ((x + P - g) * (x + P - g)) h4
      exact_mod_cast h5.le.trans_eq (mul_comm _ _)
    · have h2 := Nat.le_of_ble_eq_true h2
      have : (x : ℝ) + P ≤ g := by exact_mod_cast h2
      simp only [cond_true]
      rcases lawR_cases hP' ((x : ℝ) - g) with ⟨h, -, e⟩ | ⟨h, -, e⟩ | ⟨h, -, -, e⟩
      · rw [e]; simp
      · linarith
      · rw [e, show (x : ℝ) - g + P = 0 by linarith]; simp
  · have h1 := Nat.le_of_ble_eq_true h1
    have h3 : (g : ℝ) + P ≤ x := by exact_mod_cast h1
    simp only [cond_true]
    rw [Nat.cast_sub (by omega)]
    rcases lawR_cases hP' ((x : ℝ) - g) with ⟨h, -, e⟩ | ⟨h, -, e⟩ | ⟨-, h, -, e⟩
    · linarith
    · rw [e]; constructor <;> linarith
    · have : (x : ℝ) - g = P := by linarith
      rw [e, this]; constructor <;> (field_simp; nlinarith)
theorem law_le (x g : ℕ) {P : ℕ} (hP : 0 < P) : law x g P ≤ x + P := by
  have h := (law_real x g hP).1
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hx : (0 : ℝ) ≤ x := Nat.cast_nonneg _
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have : lawR P ((x : ℝ) - g) ≤ x + P := by
    rcases lawR_cases hP' ((x : ℝ) - g) with ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨a, b, -, e⟩
    · rw [e]; linarith
    · rw [e]; linarith
    · rw [e, div_le_iff₀ (by linarith)]; nlinarith
  exact_mod_cast h.trans this

end SigmaFifteen.Num
