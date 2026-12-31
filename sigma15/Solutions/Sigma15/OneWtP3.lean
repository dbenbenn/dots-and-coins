import Solutions.Sigma15.OneWtP2
/-!
# Weights, part 3: a node made from an exact weight has all the properties demanded in `NodeOK`
-/
set_option autoImplicit false
open MeasureTheory SigmaFourteen Finset
namespace SigmaFifteen.One
open SigmaFifteen SigmaFifteen.OneArc
noncomputable section

/-! ### Integer square roots -/
theorem go_sq (n : ℕ) : ∀ k a, a * a ≤ n → n < (a + 2 ^ k) * (a + 2 ^ k) → isq.go n k a * isq.go n k a ≤ n ∧ n < (isq.go n k a + 1) * (isq.go n k a + 1)
  | 0, a, h, h' => ⟨h, by simpa [isq.go] using h'⟩
  | k + 1, a, h, h' => by
    unfold isq.go
    split_ifs with c
    · exact go_sq n k _ c (by rwa [add_assoc, ← two_pow])
    · exact go_sq n k _ h (not_le.1 c)
theorem slow_sq (n : ℕ) : isq.go n (n.log2 / 2 + 1) 0 * isq.go n (n.log2 / 2 + 1) 0 ≤ n ∧ n < (isq.go n (n.log2 / 2 + 1) 0 + 1) * (isq.go n (n.log2 / 2 + 1) 0 + 1) := by
  refine go_sq n _ 0 (by simp) ?_
  rw [zero_add, ← pow_add]
  exact Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
theorem isq_sq (n : ℕ) : isq n * isq n ≤ n ∧ n < (isq n + 1) * (isq n + 1) := by
  unfold isq; dsimp only
  split_ifs with h1 h2
  · simpa using h1
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    refine ⟨h2.1, h2.2.trans_le ?_⟩
    have : (Float.sqrt n.toUInt64.toFloat).toUInt64.toNat ≤ (Float.sqrt n.toUInt64.toFloat).toUInt64.toNat - 1 + 1 := by omega
    exact Nat.mul_le_mul this this
  · exact slow_sq n

/-- quotients of natural numbers as real numbers -/
theorem div_bd (a b : ℕ) (hb : 0 < b) : ((a / b : ℕ) : ℝ) ≤ a / b ∧ (a : ℝ) / b < (a / b : ℕ) + 1 := by
  refine ⟨Nat.cast_div_le, ?_⟩
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_lt_iff₀ hb', mul_comm]
  exact_mod_cast Nat.lt_mul_div_succ a hb

/-! ### The boxes as rectangles of atoms -/
theorem gw_scale {k : ℕ} (h : k ≤ Dm) (x : ℕ) : gw (x * 2 ^ (Dm - k)) = x / (48 * 2 ^ k) := by
  have : (2 : ℝ) ^ Dm = 2 ^ k * 2 ^ (Dm - k) := by rw [← pow_add]; congr 1; omega
  unfold gw; rw [this]; push_cast; field_simp
theorem colJ_succ (s k j : ℕ) : colJ s k j + 2 ^ (Dm - s - k) = colJ s k (j + 1) := by unfold colJ; ring
theorem bx_eq {s k : ℕ} (h : k ≤ Dm) (i j : ℕ) : bx s k i j = Rc (i * 2 ^ (Dm - k)) (colJ s k j) (2 ^ (Dm - k)) (2 ^ (Dm - s - k)) := by
  unfold bx Rc
  rw [colJ_succ, show i * 2 ^ (Dm - k) + 2 ^ (Dm - k) = (i + 1) * 2 ^ (Dm - k) by ring, gw_scale h, gw_scale h]
  unfold gl; push_cast; rfl
theorem bxM_eq {k : ℕ} (h : k ≤ Dm) (i : ℕ) : bxM k i = Rc (i * 2 ^ (Dm - k)) 0 (2 ^ (Dm - k)) (4 * 2 ^ Dm) := by
  unfold bxM Rc
  rw [zero_add, gl_zero, gl_top, show i * 2 ^ (Dm - k) + 2 ^ (Dm - k) = (i + 1) * 2 ^ (Dm - k) by ring, gw_scale h, gw_scale h]
  push_cast; rfl

set_option maxHeartbeats 1000000 in
/-- geometry of a node, with everything in units `2^-25` as real numbers -/
theorem node_geo {W lam wv el ev : ℕ} {l0 l1 w0 w1 : ℝ} (h1 : l1 ≤ 2 ^ 25) (h2 : l1 - l0 ≤ 9 / 256 * 2 ^ 25) (h4 : w1 ≤ 1 / 3 * 2 ^ 25)
    (h5 : w1 - w0 ≤ 1 / 48 * 2 ^ 25) (a2 : 55 * 2 ^ 19 ≤ lam) (a3 : (lam : ℝ) ≤ l1) (a5 : (wv : ℝ) ≤ w1)
    (e1 : l1 ≤ lam + el) (e2 : lam ≤ l0 + el) (e3 : (el : ℝ) ≤ l1 - l0 + 2) (v1 : w1 ≤ wv + ev) (v2 : wv ≤ w0 + ev) (v3 : (ev : ℝ) ≤ w1 - w0 + 2) :
    let f := (lam + el) * ev / 2 ^ 25 + 1
    let y2 := lam * wv
    let m2 := lam * lam + 3 * (y2 * y2) / 2 ^ 50
    let mu := lam + 3 * (y2 * wv) / 2 ^ 50
    let rho := sqU (el * el + 3 * ((el * wv / 2 ^ 25 + 1 + f) * (el * wv / 2 ^ 25 + 1 + f)))
    let n : Node := ⟨W, lam, wv, el, f, rho, sqU m2 + rho + 1, m2, mu, 3⟩
    NodeOK n ∧ ∀ y : PQ, 0 < y.1 → l0 ≤ y.1 * 2 ^ 25 → y.1 * 2 ^ 25 ≤ l1 → w0 ≤ y.2 / y.1 * 2 ^ 25 → y.2 / y.1 * 2 ^ 25 ≤ w1 → y ∈ n.box := by
  intro f y2 m2 mu rho n
  have p25 : (0 : ℝ) < 2 ^ 25 := by positivity
  have hf : ((lam : ℝ) + el) * ev / 2 ^ 25 ≤ f ∧ (f : ℝ) ≤ ((lam : ℝ) + el) * ev / 2 ^ 25 + 1 := by
    have := div_bd ((lam + el) * ev) (2 ^ 25) (by positivity)
    simp only [f]; push_cast at this ⊢; constructor <;> linarith [this.1, this.2]
  have ht : (el : ℝ) * wv / 2 ^ 25 ≤ (el * wv / 2 ^ 25 : ℕ) + 1 ∧ ((el * wv / 2 ^ 25 : ℕ) : ℝ) ≤ (el : ℝ) * wv / 2 ^ 25 := by
    have := div_bd (el * wv) (2 ^ 25) (by positivity)
    push_cast at this ⊢; constructor <;> linarith [this.1, this.2]
  obtain ⟨t, ht0⟩ : ∃ t, t = el * wv / 2 ^ 25 + 1 + f := ⟨_, rfl⟩
  have rho_eq : rho = isq (el * el + 3 * (t * t)) + 1 := by rw [ht0]; rfl
  have tc : (t : ℝ) = (el * wv / 2 ^ 25 : ℕ) + 1 + f := by rw [ht0]; push_cast; ring
  have t1 : (el : ℝ) * wv / 2 ^ 25 + f ≤ t := by rw [tc]; linarith [ht.1]
  have L0 : (lam : ℝ) ≤ 2 ^ 25 := a3.trans h1
  have E0 : (el : ℝ) ≤ 1179650 := by linarith
  have V0 : (ev : ℝ) ≤ 699053 := by norm_num at h5; linarith
  have W0 : (wv : ℝ) ≤ 1 / 3 * 2 ^ 25 := a5.trans h4
  have F0 : (f : ℝ) ≤ 723700 := by
    refine hf.2.trans ?_
    have h' : ((lam : ℝ) + el) * ev ≤ (2 ^ 25 + 1179650) * 699053 := by gcongr
    have : ((lam : ℝ) + el) * ev / 2 ^ 25 ≤ 723699 := by rw [div_le_iff₀ p25]; norm_num at h' ⊢; linarith
    linarith
  have T0 : (t : ℝ) ≤ 1117000 := by
    have : (el : ℝ) * wv ≤ 1179650 * (1 / 3 * 2 ^ 25) := by gcongr
    have h' : (el : ℝ) * wv / 2 ^ 25 ≤ 1179650 / 3 := by rw [div_le_iff₀ p25]; linarith
    rw [tc]; linarith [ht.2]
  have R := isq_sq (el * el + 3 * (t * t))
  have R1 : ((el : ℝ) ^ 2 + 3 * t ^ 2) ≤ rho ^ 2 := by
    have : ((el * el + 3 * (t * t) : ℕ) : ℝ) ≤ ((isq (el * el + 3 * (t * t)) + 1) * (isq (el * el + 3 * (t * t)) + 1) : ℕ) := by exact_mod_cast R.2.le
    rw [rho_eq]; push_cast at this ⊢; linarith
  have R2 : rho ≤ 2 ^ 22 := by
    have : ((isq (el * el + 3 * (t * t)) : ℕ) : ℝ) ^ 2 ≤ 1179650 ^ 2 + 3 * 1117000 ^ 2 := by
      have h' : ((isq (el * el + 3 * (t * t)) * isq (el * el + 3 * (t * t)) : ℕ) : ℝ) ≤ ((el * el + 3 * (t * t) : ℕ) : ℝ) := by exact_mod_cast R.1
      push_cast at h'
      have x1 : (el : ℝ) ^ 2 ≤ 1179650 ^ 2 := by gcongr
      have x2 : (t : ℝ) ^ 2 ≤ 1117000 ^ 2 := by gcongr
      linarith
    have h' : ((isq (el * el + 3 * (t * t)) : ℕ) : ℝ) ≤ 4194303 := (abs_le_of_sq_le_sq' (this.trans (by norm_num)) (by norm_num)).2
    have : isq (el * el + 3 * (t * t)) ≤ 4194303 := by exact_mod_cast h'
    omega
  have c1 : n.cen.1 = lam / 2 ^ 25 := rfl
  have c2 : n.cen.2 = lam * wv / 2 ^ 50 := rfl
  have q50 : ((2 : ℝ) ^ 25) ^ 2 = 2 ^ 50 := by norm_num
  have M2 := div_bd (3 * (y2 * y2)) (2 ^ 50) (by positivity)
  have MU := div_bd (3 * (y2 * wv)) (2 ^ 50) (by positivity)
  have nc : nsq n.cen = (lam ^ 2 + 3 * (lam * wv * (lam * wv)) / 2 ^ 50) / 2 ^ 50 := by unfold nsq; rw [c1, c2]; ring
  have m2c : (m2 : ℝ) = lam ^ 2 + (3 * (y2 * y2) / 2 ^ 50 : ℕ) := by simp only [m2]; rw [Nat.cast_add, Nat.cast_mul]; ring
  have muc : (mu : ℝ) = lam + (3 * (y2 * wv) / 2 ^ 50 : ℕ) := by simp only [mu]; rw [Nat.cast_add]
  have y2c : (y2 : ℝ) = lam * wv := by simp only [y2]; push_cast; ring
  have k1 : ((3 * (y2 * y2) : ℕ) : ℝ) / (2 ^ 50 : ℕ) = 3 * (lam * wv * (lam * wv)) / 2 ^ 50 := by push_cast; rw [y2c]; norm_num
  have k2 : ((3 * (y2 * wv) : ℕ) : ℝ) / (2 ^ 50 : ℕ) = 3 * (lam * wv * wv) / 2 ^ 50 := by push_cast; rw [y2c]; norm_num
  rw [k1] at M2; rw [k2] at MU
  have M3 : (m2 : ℝ) ≤ 2 ^ 50 * nsq n.cen ∧ 2 ^ 50 * nsq n.cen ≤ m2 + 1 := by
    rw [nc, m2c, mul_div_cancel₀ _ (by positivity)]
    constructor <;> linarith [M2.1, M2.2]
  have rh : ∀ y ∈ n.box, √(nsq (y - n.cen)) ≤ (n.rho : ℝ) / 2 ^ 25 := by
    rintro y ⟨b1, b2⟩
    have b1' : |y.1 - n.cen.1| ≤ (el : ℝ) / 2 ^ 25 := b1
    have b2' : |y.2 - n.cen.2 - wv / 2 ^ 25 * (y.1 - n.cen.1)| ≤ (f : ℝ) / 2 ^ 25 := b2
    have b3 : |y.2 - n.cen.2| ≤ (t : ℝ) / 2 ^ 25 := by
      have h0 := abs_add_le (y.2 - n.cen.2 - wv / 2 ^ 25 * (y.1 - n.cen.1)) ((wv : ℝ) / 2 ^ 25 * (y.1 - n.cen.1))
      rw [sub_add_cancel] at h0
      have h' : |(wv : ℝ) / 2 ^ 25 * (y.1 - n.cen.1)| ≤ (wv : ℝ) / 2 ^ 25 * ((el : ℝ) / 2 ^ 25) := by
        rw [abs_mul, abs_of_nonneg (by positivity)]; gcongr
      calc _ ≤ (f : ℝ) / 2 ^ 25 + wv / 2 ^ 25 * (el / 2 ^ 25) := by linarith
        _ = (el * wv / 2 ^ 25 + f) / 2 ^ 25 := by ring
        _ ≤ _ := by gcongr
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have x1 := sq_le_sq' (abs_le.1 b1').1 (abs_le.1 b1').2
    have x2 := sq_le_sq' (abs_le.1 b3).1 (abs_le.1 b3).2
    calc nsq (y - n.cen) = (y.1 - n.cen.1) ^ 2 + 3 * (y.2 - n.cen.2) ^ 2 := rfl
      _ ≤ (el / 2 ^ 25) ^ 2 + 3 * (t / 2 ^ 25) ^ 2 := by linarith
      _ = (el ^ 2 + 3 * t ^ 2) / (2 ^ 25) ^ 2 := by ring
      _ ≤ rho ^ 2 / (2 ^ 25) ^ 2 := by gcongr
      _ = _ := by rw [← div_pow]
  refine ⟨⟨?_, a2, ?_, rh, R2, ?_, ?_, ?_, ?_, ?_, rfl⟩, ?_⟩
  · show lam ≤ 2 ^ 25; exact_mod_cast L0
  · show 3 * wv ≤ 2 ^ 25
    have : (3 : ℝ) * wv ≤ 2 ^ 25 := by linarith
    exact_mod_cast this
  · intro y hy
    have S := isq_sq m2
    have s0 : √(nsq n.cen) ≤ (isq m2 + 2 : ℝ) / 2 ^ 25 := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have : (m2 : ℝ) + 1 ≤ (isq m2 + 1 : ℝ) * (isq m2 + 1) := by exact_mod_cast S.2
      rw [div_pow, q50, le_div_iff₀ (by positivity)]
      nlinarith [M3.2, (Nat.cast_nonneg (isq m2) : (0 : ℝ) ≤ _)]
    have := sqrt_nsq_add_le n.cen (y - n.cen)
    rw [add_sub_cancel] at this
    refine (this.trans (add_le_add s0 (rh y hy))).trans (le_of_eq ?_)
    show ((isq m2 : ℝ) + 2) / 2 ^ 25 + (rho : ℝ) / 2 ^ 25 = ((sqU m2 + rho + 1 : ℕ) : ℝ) / 2 ^ 25
    unfold sqU; push_cast; ring
  · show (m2 : ℝ) / 2 ^ 50 ≤ _; rw [div_le_iff₀ (by positivity), mul_comm]; exact M3.1
  · show _ ≤ ((m2 : ℝ) + 4) / 2 ^ 50; rw [le_div_iff₀ (by positivity), mul_comm]; linarith [M3.2]
  · show (mu : ℝ) / 2 ^ 25 ≤ n.cen.1 * (1 + 3 * ((wv : ℝ) / 2 ^ 25) ^ 2)
    rw [c1, muc, div_le_iff₀ p25]
    have : (lam : ℝ) / 2 ^ 25 * (1 + 3 * ((wv : ℝ) / 2 ^ 25) ^ 2) * 2 ^ 25 = lam + 3 * (lam * wv * wv) / 2 ^ 50 := by ring
    rw [this]; linarith [MU.1]
  · show n.cen.1 * (1 + 3 * ((wv : ℝ) / 2 ^ 25) ^ 2) ≤ ((mu : ℝ) + 4) / 2 ^ 25
    rw [c1, muc, le_div_iff₀ p25]
    have : (lam : ℝ) / 2 ^ 25 * (1 + 3 * ((wv : ℝ) / 2 ^ 25) ^ 2) * 2 ^ 25 = lam + 3 * (lam * wv * wv) / 2 ^ 50 := by ring
    rw [this]; linarith [MU.2]
  · intro y p b1 b2 b3 b4
    refine ⟨?_, ?_⟩
    · show |y.1 - lam / 2 ^ 25| ≤ (el : ℝ) / 2 ^ 25
      have e : y.1 - lam / 2 ^ 25 = (y.1 * 2 ^ 25 - lam) / 2 ^ 25 := by ring
      rw [e, abs_div, abs_of_pos p25]; gcongr
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · show |y.2 - lam * wv / 2 ^ 50 - wv / 2 ^ 25 * (y.1 - lam / 2 ^ 25)| ≤ (f : ℝ) / 2 ^ 25
      have e : y.2 - lam * wv / 2 ^ 50 - wv / 2 ^ 25 * (y.1 - lam / 2 ^ 25) = (y.1 * 2 ^ 25) * (y.2 / y.1 * 2 ^ 25 - wv) / 2 ^ 50 := by field_simp; ring
      have v : |y.2 / y.1 * 2 ^ 25 - wv| ≤ (ev : ℝ) := abs_le.2 ⟨by linarith, by linarith⟩
      rw [e, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < y.1 * 2 ^ 25), abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 50)]
      calc _ ≤ ((lam : ℝ) + el) * ev / 2 ^ 50 := by gcongr; linarith
        _ = ((lam : ℝ) + el) * ev / 2 ^ 25 / 2 ^ 25 := by ring
        _ ≤ _ := by gcongr; exact hf.1

/-! ### Means -/
theorem mean_bd {u : PQ → ℝ} (hu : Dens u) (i j z z' : ℕ) :
    gl j * (∫ y in Rc i j z z', u y) ≤ (∫ y in Rc i j z z', u y * y.1) ∧ (∫ y in Rc i j z z', u y * y.1) ≤ gl (j + z') * (∫ y in Rc i j z z', u y) ∧
    gw i * (∫ y in Rc i j z z', u y * y.1) ≤ (∫ y in Rc i j z z', u y * y.2) ∧ (∫ y in Rc i j z z', u y * y.2) ≤ gw (i + z) * (∫ y in Rc i j z z', u y * y.1) ∧
    gw i * (∫ y in Rc i j z z', u y) ≤ (∫ y in Rc i j z z', u y * (y.2 / y.1)) ∧ (∫ y in Rc i j z z', u y * (y.2 / y.1)) ≤ gw (i + z) * (∫ y in Rc i j z z', u y) := by
  have I0 := int_u hu i j z z'
  have I1 := int_uG hu .fst i j z z'; have I2 := int_uG hu .snd i j z z'; have I3 := int_uG hu .quo i j z z'
  have m := meas_Rc i j z z'
  simp only [← integral_const_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine setIntegral_mono_on (I0.const_mul _) I1 m fun y hy => ?_
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (mem_Rc hy).2.1 (hu.nn y)
  · refine setIntegral_mono_on I1 (I0.const_mul _) m fun y hy => ?_
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right (mem_Rc hy).2.2.1.le (hu.nn y)
  · refine setIntegral_mono_on (I1.const_mul _) I2 m fun y hy => ?_
    rw [mul_left_comm, mul_comm (gw i)]; exact mul_le_mul_of_nonneg_left hy.2.1 (hu.nn y)
  · refine setIntegral_mono_on I2 (I1.const_mul _) m fun y hy => ?_
    rw [mul_left_comm, mul_comm (gw _)]; exact mul_le_mul_of_nonneg_left hy.2.2.le (hu.nn y)
  · refine setIntegral_mono_on (I0.const_mul _) I3 m fun y hy => ?_
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (mem_Rc hy).2.2.2.1 (hu.nn y)
  · refine setIntegral_mono_on I3 (I0.const_mul _) m fun y hy => ?_
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right (mem_Rc hy).2.2.2.2.le (hu.nn y)
theorem int_sub_c {u g : PQ → ℝ} (hu : Dens u) (hg : IsG g) (c : ℝ) (i j z z' : ℕ) :
    ∫ y in Rc i j z z', u y * (g y - c) = (∫ y in Rc i j z z', u y * g y) - c * ∫ y in Rc i j z z', u y := by
  rw [← integral_const_mul, ← integral_sub (int_uG hu hg _ _ _ _) ((int_u hu _ _ _ _).const_mul _)]
  congr 1; ext y; ring

/-- what `TreeOK` demands of one node -/
def NodeGood (n : Node) (S : Set PQ) (u : PQ → ℝ) : Prop :=
    (n.W = 0 → ∫ y in S, u y = 0) ∧
    (n.W ≠ 0 → 0 < (∫ y in S, u y) ∧ NodeOK n ∧ S ⊆ n.box ∧ ∫ y in S, u y ≤ (n.W : ℝ) / 2 ^ 50 ∧ ((n.W : ℝ) - 1) / 2 ^ 50 ≤ ∫ y in S, u y ∧
      |∫ y in S, u y * (y.1 - n.cen.1)| ≤ (n.dc : ℝ) / 2 ^ 25 * ∫ y in S, u y ∧
      |∫ y in S, u y * (y.2 - n.cen.2)| ≤ (n.dc : ℝ) / 2 ^ 25 * ∫ y in S, u y)
def MNodeGood (n : MNode) (S : Set PQ) (v : PQ → ℝ) : Prop :=
    n.W ≠ 0 → MNodeOK n ∧ (∀ y ∈ S, (y.2 / y.1, (0 : ℝ)) ∈ n.box) ∧ (n.W : ℝ) / 2 ^ 50 ≤ ∫ y in S, v y ∧
      |∫ y in S, v y * (y.2 / y.1 - n.cen.1)| ≤ (n.dc : ℝ) / 2 ^ 25 * ∫ y in S, v y
end
end SigmaFifteen.One
