import Solutions.Sigma15.OneSpec
import Solutions.Sigma15.Trig
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
/-!
# The one-partner bound by arcs, part A: the table of arccos, tangents and chords are right
-/
set_option autoImplicit false
open MeasureTheory SigmaFourteen Finset
namespace SigmaFifteen.One
open SigmaFifteen SigmaFifteen.OneArc

/-! ### The square root -/
theorem isq_go (n b a : ℕ) (h0 : a * a ≤ n) (h1 : n < (a + 2 ^ b) * (a + 2 ^ b)) : isq.go n b a * isq.go n b a ≤ n ∧ n < (isq.go n b a + 1) * (isq.go n b a + 1) := by
  induction b generalizing a with
  | zero => simpa [isq.go] using ⟨h0, h1⟩
  | succ b ih =>
    rw [isq.go]; split_ifs with h
    · exact ih _ h (by rw [pow_succ] at h1; convert h1 using 2 <;> ring)
    · exact ih _ h0 (not_le.1 h)

theorem isq_slow (n : ℕ) : isq.Nat.sqrt n * isq.Nat.sqrt n ≤ n ∧ n < (isq.Nat.sqrt n + 1) * (isq.Nat.sqrt n + 1) := by
  unfold isq.Nat.sqrt
  refine isq_go n _ 0 (by simp) ?_
  have h : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
  refine h.trans_le ?_
  rw [zero_add, ← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem isq_ok (n : ℕ) : isq n = Nat.sqrt n := by
  have key : isq n * isq n ≤ n ∧ n < (isq n + 1) * (isq n + 1) := by
    unfold isq
    dsimp only
    generalize (Float.sqrt n.toUInt64.toFloat).toUInt64.toNat = g
    split_ifs with h h'
    · simpa using h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
      have : 1 ≤ g := by
        rcases Nat.eq_zero_or_pos g with h0 | h0
        · subst h0; omega
        · exact h0
      rw [Nat.sub_add_cancel this]; exact h'
    · exact isq_slow n
  exact (Nat.eq_sqrt.2 key)

/-! ### The recursion of the table -/
/-- entry `k` -/
def ent : ℕ → ℕ × ℕ
  | 0 => (2 ^ 64 - 1, 0)
  | k + 1 => (((ent k).1 * stepC - (ent k).2 * stepS) / 2 ^ 64, ((ent k).2 * stepC + (ent k).1 * stepS) / 2 ^ 64)

theorem unitv_ok (n : ℕ) : ∀ (m : ℕ) (A : Array (ℕ × ℕ)), A.size = m + 1 → (∀ i ≤ m, A[i]! = ent i) →
    (unitv n A).size = m + n + 1 ∧ ∀ i ≤ m + n, (unitv n A)[i]! = ent i := by
  induction n with
  | zero => intro m A h h'; exact ⟨h, h'⟩
  | succ n ih =>
    intro m A h h'
    rw [unitv]
    have hb : A.back! = ent m := by
      rw [← h' m le_rfl, Array.back!, h, Nat.add_sub_cancel]
    have := ih (m + 1) (A.push (ent (m + 1))) (by simp [h]) (fun i hi => by
      rcases Nat.lt_or_ge i (m + 1) with h1 | h1
      · rw [← h' i (by omega), getElem!_pos _ _ (by simp [h]; omega), getElem!_pos _ _ (by omega), Array.getElem_push_lt (by omega)]
      · have : i = m + 1 := by omega
        subst this
        rw [getElem!_pos _ _ (by simp [h])]; simp [← h])
    rw [hb]
    rw [show m + 1 + n = m + (n + 1) by ring] at this
    exact this

theorem tabv : (unitv NT #[(2 ^ 64 - 1, 0)]).size = NT + 1 ∧ ∀ i ≤ NT, (unitv NT #[(2 ^ 64 - 1, 0)])[i]! = ent i := by
  have := unitv_ok NT 0 #[(2 ^ 64 - 1, 0)] rfl (fun i hi => by rw [Nat.le_zero.1 hi]; rfl)
  simpa using this

/-- the step -/
noncomputable def ust : ℝ := Real.pi / (2 * NT)
theorem th_eq (k : ℕ) : th k = k * ust := by unfold th ust; ring
theorem NTv : (NT : ℝ) = 98304 := by norm_num [NT]
theorem pi1 : (piN : ℝ) ≤ Real.pi * 2 ^ 64 := by have := Real.pi_gt_d20; norm_num [piN]; linarith
theorem pi2 : Real.pi * 2 ^ 64 ≤ piN + 1 := by have := Real.pi_lt_d20; norm_num [piN]; linarith
theorem stT : (stepT : ℝ) = 294759906334518 := by norm_num [stepT, piN]
theorem stC : (stepC : ℝ) = 18446744071354572275 := by norm_num [stepC, stepT, piN]
theorem stS : (stepS : ℝ) = 294759906321975 := by norm_num [stepS, stepT, piN]
theorem ust1 : (stepT : ℝ) / 2 ^ 64 ≤ ust := by
  have := Real.pi_gt_d20; rw [stT, ust, NTv, div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith
theorem ust2 : ust ≤ (stepT + 1 : ℝ) / 2 ^ 64 := by
  have := Real.pi_lt_d20; rw [stT, ust, NTv, div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith
theorem ust0 : 0 < ust := by unfold ust; rw [NTv]; positivity

theorem step_ok : Model.UV ((stepC : ℝ) / 2 ^ 64) ((stepS : ℝ) / 2 ^ 64) ust (4 / 2 ^ 64) := by
  have h := Model.UV.small (t := (stepT : ℝ) / 2 ^ 64) (by rw [stT, abs_of_pos (by norm_num)]; norm_num)
  have h2 := h.round (c' := (stepC : ℝ) / 2 ^ 64) (s' := (stepS : ℝ) / 2 ^ 64) (ρ := 1 / 2 ^ 64) (by norm_num) (by rw [stC, stS, stT]; norm_num)
  have h3 := h2.angle (v := ust) (η := 1 / 2 ^ 64) (by
    have a := ust1; have b := ust2; rw [abs_le]; constructor
    · have : (stepT + 1 : ℝ) / 2 ^ 64 = stepT / 2 ^ 64 + 1 / 2 ^ 64 := by ring
      linarith
    · have : (0 : ℝ) < 1 / 2 ^ 64 := by norm_num
      linarith)
  refine h3.mono ?_
  rw [stT, abs_of_pos (by norm_num)]; norm_num

theorem step_n : ((stepC : ℝ) / 2 ^ 64) ^ 2 + ((stepS : ℝ) / 2 ^ 64) ^ 2 ≤ 1 := by rw [stC, stS]; norm_num

theorem natdiv {a b : ℕ} (hb : 0 < b) : (a : ℝ) / b - 1 < ((a / b : ℕ) : ℝ) ∧ ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b := by
  refine ⟨?_, Nat.cast_div_le⟩
  have := Nat.lt_div_mul_add hb (a := a)
  have h : (a : ℝ) < (a / b : ℕ) * b + b := by exact_mod_cast this
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hb']; linarith

theorem cos_th {k : ℕ} (hk : k ≤ NT) : 0 ≤ Real.cos (th k) := by
  apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le <;> unfold th <;> rw [NTv]
  · have := Real.pi_pos; have : 0 ≤ Real.pi * k / (2 * 98304) := by positivity
    linarith
  · have : (k : ℝ) ≤ 98304 := by rw [← NTv]; exact_mod_cast hk
    have := Real.pi_pos
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith

/-- entries are within `(8 k + 1) 2^-64` of the unit vectors -/
theorem ent_ok : ∀ k ≤ NT, ((ent k).1 / 2 ^ 64 : ℝ) ^ 2 + ((ent k).2 / 2 ^ 64 : ℝ) ^ 2 ≤ 1 ∧
    Model.UV ((ent k).1 / 2 ^ 64 : ℝ) ((ent k).2 / 2 ^ 64 : ℝ) (th k) ((8 * k + 1) / 2 ^ 64) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨by norm_num [ent], by norm_num, ?_⟩
    norm_num [ent, th]
  | succ k ih =>
    intro hk
    obtain ⟨n1, uv⟩ := ih (by omega)
    set c : ℝ := (ent k).1 / 2 ^ 64 with hc
    set s : ℝ := (ent k).2 / 2 ^ 64 with hs
    set c1 : ℝ := (stepC : ℝ) / 2 ^ 64 with hc1
    set s1 : ℝ := (stepS : ℝ) / 2 ^ 64 with hs1
    have p0 : (0 : ℝ) < 2 ^ 64 := by norm_num
    have ad := uv.add step_ok n1
    rw [show th k + ust = th (k + 1) by rw [th_eq, th_eq]; push_cast; ring] at ad
    have cT := cos_th hk
    change Model.UV (c * c1 - s * s1) (s * c1 + c * s1) (th (k + 1)) ((8 * k + 1) / 2 ^ 64 + 4 / 2 ^ 64) at ad
    -- the two new entries
    have c0 : 0 ≤ c := by positivity
    have s0 : 0 ≤ s := by positivity
    have c10 : 0 ≤ c1 := by positivity
    have s10 : 0 ≤ s1 := by positivity
    have e2 : ((ent (k + 1)).2 / 2 ^ 64 : ℝ) ≤ s * c1 + c * s1 ∧ s * c1 + c * s1 - 1 / 2 ^ 64 ≤ (ent (k + 1)).2 / 2 ^ 64 := by
      have := natdiv (a := (ent k).2 * stepC + (ent k).1 * stepS) (b := 2 ^ 64) (by norm_num)
      have hh : (((ent k).2 * stepC + (ent k).1 * stepS : ℕ) : ℝ) / ((2 ^ 64 : ℕ) : ℝ) = (s * c1 + c * s1) * 2 ^ 64 := by
        rw [hc, hs, hc1, hs1]; push_cast; ring
      rw [hh] at this
      change (((((ent k).2 * stepC + (ent k).1 * stepS) / 2 ^ 64 : ℕ) : ℝ)) / 2 ^ 64 ≤ _ ∧ _ ≤ (((((ent k).2 * stepC + (ent k).1 * stepS) / 2 ^ 64 : ℕ) : ℝ)) / 2 ^ 64
      constructor
      · rw [div_le_iff₀ p0]; exact this.2
      · rw [le_div_iff₀ p0, sub_mul, div_mul_cancel₀ _ p0.ne']; exact this.1.le
    have e1 : ((ent (k + 1)).1 / 2 ^ 64 : ℝ) ≤ max (c * c1 - s * s1) 0 ∧ max (c * c1 - s * s1) 0 - 1 / 2 ^ 64 ≤ (ent (k + 1)).1 / 2 ^ 64 := by
      have := natdiv (a := (ent k).1 * stepC - (ent k).2 * stepS) (b := 2 ^ 64) (by norm_num)
      have hh : (((ent k).1 * stepC - (ent k).2 * stepS : ℕ) : ℝ) / ((2 ^ 64 : ℕ) : ℝ) = max (c * c1 - s * s1) 0 * 2 ^ 64 := by
        have e : c * c1 - s * s1 = ((ent k).1 * stepC - (ent k).2 * stepS) / 2 ^ 128 := by rw [hc, hs, hc1, hs1]; ring
        rcases le_total ((ent k).2 * stepS) ((ent k).1 * stepC) with h | h
        · have h' : ((ent k).2 * stepS : ℝ) ≤ (ent k).1 * stepC := by exact_mod_cast h
          rw [Nat.cast_sub h, max_eq_left (by rw [e]; exact div_nonneg (by linarith) (by norm_num)), e]
          push_cast; ring
        · have h' : ((ent k).1 * stepC : ℝ) ≤ (ent k).2 * stepS := by exact_mod_cast h
          rw [Nat.sub_eq_zero_of_le h, max_eq_right (by rw [e]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))]
          simp
      rw [hh] at this
      change (((((ent k).1 * stepC - (ent k).2 * stepS) / 2 ^ 64 : ℕ) : ℝ)) / 2 ^ 64 ≤ _ ∧ _ ≤ (((((ent k).1 * stepC - (ent k).2 * stepS) / 2 ^ 64 : ℕ) : ℝ)) / 2 ^ 64
      constructor
      · rw [div_le_iff₀ p0]; exact this.2
      · rw [le_div_iff₀ p0, sub_mul, div_mul_cancel₀ _ p0.ne']; exact this.1.le
    have x0 : (0 : ℝ) ≤ (ent (k + 1)).1 / 2 ^ 64 := by positivity
    have y0 : (0 : ℝ) ≤ (ent (k + 1)).2 / 2 ^ 64 := by positivity
    generalize ((ent (k + 1)).1 / 2 ^ 64 : ℝ) = x at *
    generalize ((ent (k + 1)).2 / 2 ^ 64 : ℝ) = y at *
    have u0 : (0 : ℝ) < 1 / 2 ^ 64 := by norm_num
    constructor
    · have mm : max (c * c1 - s * s1) 0 ^ 2 ≤ (c * c1 - s * s1) ^ 2 := by
        rcases le_total 0 (c * c1 - s * s1) with h | h
        · rw [max_eq_left h]
        · rw [max_eq_right h]; simpa using sq_nonneg (c * c1 - s * s1)
      have a1 : x ^ 2 ≤ max (c * c1 - s * s1) 0 ^ 2 := pow_le_pow_left₀ x0 e1.1 2
      have a2 : y ^ 2 ≤ (s * c1 + c * s1) ^ 2 := pow_le_pow_left₀ y0 e2.1 2
      have a3 : (c * c1 - s * s1) ^ 2 + (s * c1 + c * s1) ^ 2 = (c ^ 2 + s ^ 2) * (c1 ^ 2 + s1 ^ 2) := by ring
      have a4 : (c ^ 2 + s ^ 2) * (c1 ^ 2 + s1 ^ 2) ≤ 1 := mul_le_one₀ n1 (by positivity) step_n
      linarith
    · have t1 : Model.UV (max (c * c1 - s * s1) 0) (s * c1 + c * s1) (th (k + 1)) ((8 * k + 1) / 2 ^ 64 + 4 / 2 ^ 64) := by
        refine ⟨ad.1, le_trans ?_ ad.2⟩
        have : (max (c * c1 - s * s1) 0 - Real.cos (th (k + 1))) ^ 2 ≤ (c * c1 - s * s1 - Real.cos (th (k + 1))) ^ 2 := by
          rcases le_total 0 (c * c1 - s * s1) with h | h
          · rw [max_eq_left h]
          · rw [max_eq_right h]; nlinarith
        linarith
      have t2 := t1.round (c' := x) (s' := y) (ρ := 2 / 2 ^ 64) (by norm_num) (by
        have b1 : (x - max (c * c1 - s * s1) 0) ^ 2 ≤ (1 / 2 ^ 64) ^ 2 := sq_le_sq' (by linarith [e1.2]) (by linarith [e1.1])
        have b2 : (y - (s * c1 + c * s1)) ^ 2 ≤ (1 / 2 ^ 64) ^ 2 := sq_le_sq' (by linarith [e2.2]) (by linarith [e2.1])
        have : ((2 : ℝ) / 2 ^ 64) ^ 2 = 4 * (1 / 2 ^ 64) ^ 2 := by ring
        have : (0 : ℝ) ≤ (1 / 2 ^ 64) ^ 2 := by positivity
        linarith)
      refine t2.mono ?_
      push_cast
      rw [← add_div, ← add_div, div_le_div_iff_of_pos_right p0]; linarith

/-- the entries: bounds in the units `2^-64` -/
theorem ent_bd {k : ℕ} (hk : k ≤ NT) : |((ent k).1 : ℝ) - 2 ^ 64 * Real.cos (th k)| ≤ (8 * k + 1 : ℝ) ∧ |((ent k).2 : ℝ) - 2 ^ 64 * Real.sin (th k)| ≤ (8 * k + 1 : ℝ) := by
  have h := (ent_ok k hk).2
  have p0 : (0 : ℝ) < 2 ^ 64 := by norm_num
  have a : |((ent k).1 / 2 ^ 64 : ℝ) - Real.cos (th k)| ≤ (8 * k + 1) / 2 ^ 64 := abs_le_of_sq_le_sq (by nlinarith [h.2, sq_nonneg ((ent k).2 / 2 ^ 64 - Real.sin (th k))]) h.1
  have b : |((ent k).2 / 2 ^ 64 : ℝ) - Real.sin (th k)| ≤ (8 * k + 1) / 2 ^ 64 := abs_le_of_sq_le_sq (by nlinarith [h.2, sq_nonneg ((ent k).1 / 2 ^ 64 - Real.cos (th k))]) h.1
  rw [le_div_iff₀ p0, ← abs_of_pos p0, ← abs_mul, abs_of_pos p0] at a b
  rw [sub_mul, div_mul_cancel₀ _ p0.ne', mul_comm (Real.cos _)] at a
  rw [sub_mul, div_mul_cancel₀ _ p0.ne', mul_comm (Real.sin _)] at b
  exact ⟨a, b⟩

theorem getI {α β : Type*} [Inhabited α] [Inhabited β] (A : Array α) (f : ℕ → α → β) (k : ℕ) (h : k < A.size) : (A.mapIdx f)[k]! = f k A[k]! := by
  rw [getElem!_pos (A.mapIdx f) k (by simpa using h), getElem!_pos A k h, Array.getElem_mapIdx]

theorem th_nn (k : ℕ) : 0 ≤ th k := by unfold th; positivity
theorem th_le {k : ℕ} (hk : k ≤ NT) : th k ≤ Real.pi / 2 := by
  have : (k : ℝ) ≤ 98304 := by rw [← NTv]; exact_mod_cast hk
  have := Real.pi_pos
  unfold th; rw [NTv, div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith
theorem th_NT : th NT = Real.pi / 2 := by unfold th; rw [NTv]; ring
theorem th_zero : th 0 = 0 := by simp [th]
/-- `sin θ_k ≥ k / NT` -/
theorem sin_ge {k : ℕ} (hk : k ≤ NT) : (k : ℝ) / 98304 ≤ Real.sin (th k) := by
  have := Real.mul_le_sin (th_nn k) (th_le hk)
  refine le_trans (le_of_eq ?_) this
  have := Real.pi_pos
  unfold th; rw [NTv]; field_simp
theorem sin_pos {k : ℕ} (hk : k ≤ NT) (h0 : 0 < k) : 0 < Real.sin (th k) := by
  have : (0 : ℝ) < k := by exact_mod_cast h0
  exact lt_of_lt_of_le (by positivity) (sin_ge hk)
theorem tsl_pos {k : ℕ} (hk : k ≤ NT) (h0 : 0 < k) : 0 < tsl k := by
  have := sin_pos hk h0; have := Real.pi_pos; unfold tsl; positivity

theorem cast_sub_le' (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h]; have : (a : ℝ) ≤ b := by exact_mod_cast h
    simp; linarith

theorem sg_ok {k : ℕ} (hk : k ≤ NT) (h0 : 0 < k) : tsl k ≤ ((12 * 2 ^ 14 * 2 ^ 128 / (piN * ((ent k).2 - 8 * (k + 1))) + 1 : ℕ) : ℝ) ∧
    ((12 * 2 ^ 14 * 2 ^ 128 / (piN * ((ent k).2 - 8 * (k + 1))) + 1 : ℕ) : ℝ) ≤ tsl k * (1 + 1 / 2 ^ 30) + 2 := by
  have b := abs_le.1 (ent_bd hk).2
  have s1 := sin_ge hk
  have s0 := sin_pos hk h0
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast h0
  have big : (2 : ℝ) ^ 64 * (k / 98304) ≤ 2 ^ 64 * Real.sin (th k) := mul_le_mul_of_nonneg_left s1 (by norm_num)
  have cv : (2 : ℝ) ^ 64 * (k / 98304) = 187649984473770.66 * k + (2 ^ 64 / 98304 - 187649984473770.66) * k := by ring
  have cv2 : (0 : ℝ) ≤ (2 ^ 64 / 98304 - 187649984473770.66) * k := mul_nonneg (by norm_num) (by linarith)
  have hle : 8 * (k + 1) ≤ (ent k).2 := by
    have : (8 * (k + 1) : ℝ) ≤ (ent k).2 := by linarith [b.1]
    exact_mod_cast this
  set q : ℕ := (ent k).2 - 8 * (k + 1) with hq
  have q1 : (q : ℝ) = (ent k).2 - 8 * (k + 1) := by rw [hq, Nat.cast_sub hle]; push_cast; ring
  have qhi : (q : ℝ) ≤ 2 ^ 64 * Real.sin (th k) := by rw [q1]; linarith [b.2]
  have qlo : 2 ^ 64 * Real.sin (th k) - 32 * k ≤ (q : ℝ) := by rw [q1]; linarith [b.1]
  have q0 : (0 : ℝ) < q := by linarith
  have q0' : 0 < q := by exact_mod_cast q0
  have pp : (0 : ℝ) < piN := by norm_num [piN]
  have pp' : 0 < piN := by norm_num [piN]
  have hpi := Real.pi_pos
  have d := natdiv (a := 12 * 2 ^ 14 * 2 ^ 128) (b := piN * q) (Nat.mul_pos pp' q0')
  have pq : (0 : ℝ) < piN * q := by positivity
  have e : ((12 * 2 ^ 14 * 2 ^ 128 : ℕ) : ℝ) / ((piN * q : ℕ) : ℝ) = 12 * 2 ^ 14 * 2 ^ 128 / (piN * q) := by push_cast; ring
  rw [e] at d
  rw [Nat.cast_add, Nat.cast_one]
  constructor
  · refine le_trans ?_ (by linarith [d.1] : (12 * 2 ^ 14 * 2 ^ 128 / (piN * q) : ℝ) ≤ _)
    unfold tsl
    rw [div_le_div_iff₀ (by positivity) pq]
    have : (piN * q : ℝ) ≤ (Real.pi * 2 ^ 64) * (2 ^ 64 * Real.sin (th k)) := mul_le_mul pi1 qhi q0.le (by positivity)
    nlinarith
  · have : (12 * 2 ^ 14 * 2 ^ 128 / (piN * q) : ℝ) ≤ tsl k * (1 + 1 / 2 ^ 30) := by
      unfold tsl
      rw [div_mul_eq_mul_div, div_le_div_iff₀ pq (by positivity)]
      have a1 : Real.pi * 2 ^ 64 ≤ piN * (1 + 1 / 2 ^ 40) := by refine pi2.trans ?_; norm_num [piN]
      have a2 : 2 ^ 64 * Real.sin (th k) ≤ q * (1 + 1 / 2 ^ 40) := by linarith
      have a3 := mul_le_mul a1 a2 (by positivity) (by positivity)
      have a4 : (piN * (1 + 1 / 2 ^ 40) * (q * (1 + 1 / 2 ^ 40)) : ℝ) ≤ (piN * q) * (1 + 1 / 2 ^ 30) := by
        have : (piN * (1 + 1 / 2 ^ 40) * (q * (1 + 1 / 2 ^ 40)) : ℝ) = (piN * q) * ((1 + 1 / 2 ^ 40) ^ 2) := by ring
        rw [this]; exact mul_le_mul_of_nonneg_left (by norm_num) pq.le
      have a5 := a3.trans a4
      nlinarith
    linarith [d.2]

theorem ent_NT_cos {k : ℕ} (hk : k ≤ NT) : (8 * k + 1 : ℝ) ≤ 2 ^ 20 := by
  have : (k : ℝ) ≤ 98304 := by rw [← NTv]; exact_mod_cast hk
  norm_num; linarith

theorem ek_nn (k : ℕ) : (0 : ℝ) ≤ 8 * k + 1 := by positivity

theorem mkTab_ok : TabOK mkTab := by
  obtain ⟨sz, hv⟩ := tabv
  have E : ∀ k ≤ NT, ∀ {β : Type} [Inhabited β] (f : ℕ → ℕ × ℕ → β), ((unitv NT #[(2 ^ 64 - 1, 0)]).mapIdx f)[k]! = f k (ent k) := fun k hk β _ f => by
    rw [getI _ _ _ (by omega), hv k hk]
  have P34 : (0 : ℝ) < 2 ^ 34 := by norm_num
  have clE : ∀ k ≤ NT, mkTab.cl[k]! = if k = 0 then 2 ^ 30 else if k = NT then 0 else ((ent k).1 - 2 ^ 24) / 2 ^ 34 := by intro k hk; unfold mkTab; dsimp only; rw [E k hk]
  have cuE : ∀ k ≤ NT, mkTab.cu[k]! = if k = 0 then 2 ^ 30 else if k = NT then 0 else ((ent k).1 + 2 ^ 24) / 2 ^ 34 + 1 := by intro k hk; unfold mkTab; dsimp only; rw [E k hk]
  have sgE : ∀ k ≤ NT, mkTab.sg[k]! = if k = 0 then 0 else 12 * 2 ^ 14 * 2 ^ 128 / (piN * ((ent k).2 - 8 * (k + 1))) + 1 := by intro k hk; unfold mkTab; dsimp only; rw [E k hk]
  have zE : ∀ k ≤ NT, mkTab.z[k]! = ((ent k).1 + k * stepT * (ent k).2 / 2 ^ 64 - 2 ^ 34) / 2 ^ 34 := by intro k hk; unfold mkTab; dsimp only; rw [E k hk]
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk h0 => ?_, fun k hk h0 => ?_, fun k hk h0 => ?_⟩
  · rw [clE k hk]; split_ifs with h h'
    · subst h; rw [th_zero, Real.cos_zero]; norm_num
    · subst h'; rw [th_NT, Real.cos_pi_div_two]; simp
    · have b := abs_le.1 (ent_bd hk).1
      have n := ent_NT_cos hk
      have c0 := cos_th hk
      have d := (natdiv (a := (ent k).1 - 2 ^ 24) (b := 2 ^ 34) (by norm_num)).2
      refine d.trans ?_
      rw [show ((2 ^ 34 : ℕ) : ℝ) = 2 ^ 34 by norm_num, div_le_iff₀ P34]
      rcases le_total (2 ^ 24) (ent k).1 with h1 | h1
      · rw [Nat.cast_sub h1]; push_cast
        norm_num at n ⊢; linarith [b.2]
      · rw [Nat.sub_eq_zero_of_le h1]; simp only [Nat.cast_zero]; positivity
  · rw [cuE k hk]; split_ifs with h h'
    · subst h; rw [th_zero, Real.cos_zero]; norm_num
    · subst h'; rw [th_NT, Real.cos_pi_div_two]; simp
    · have b := abs_le.1 (ent_bd hk).1
      have n := ent_NT_cos hk
      have d := (natdiv (a := (ent k).1 + 2 ^ 24) (b := 2 ^ 34) (by norm_num)).1
      rw [Nat.cast_add, Nat.cast_one]
      refine le_trans ?_ (sub_lt_iff_lt_add.1 d).le
      rw [show ((2 ^ 34 : ℕ) : ℝ) = 2 ^ 34 by norm_num, le_div_iff₀ P34]
      push_cast
      norm_num at n ⊢; linarith [b.1]
  · rw [cuE k hk, clE k hk]; split_ifs with h h'
    · omega
    · omega
    · omega
  · rw [sgE k hk, if_neg h0.ne']; exact (sg_ok hk h0).1
  · rw [sgE k hk, if_neg h0.ne']; exact (sg_ok hk h0).2
  · have hk' := hk.le
    rw [zE k hk']
    have b := abs_le.1 (ent_bd hk').1
    have b' := abs_le.1 (ent_bd hk').2
    have n := ent_NT_cos hk'
    have c0 := cos_th hk'
    have s0 := (sin_pos hk' h0).le
    have t0 := th_nn k
    have t1 : th k ≤ 2 := (th_le hk').trans (by linarith [Real.pi_lt_d2])
    have d := (natdiv (a := (ent k).1 + k * stepT * (ent k).2 / 2 ^ 64 - 2 ^ 34) (b := 2 ^ 34) (by norm_num)).2
    refine d.trans ?_
    rw [show ((2 ^ 34 : ℕ) : ℝ) = 2 ^ 34 by norm_num, div_le_iff₀ P34]
    have d2 := (natdiv (a := k * stepT * (ent k).2) (b := 2 ^ 64) (by norm_num)).2
    have a1 : (k * stepT : ℝ) ≤ th k * 2 ^ 64 := by
      rw [th_eq]; have := mul_le_mul_of_nonneg_left ust1 (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
      rw [mul_div_assoc', div_le_iff₀ (by norm_num)] at this; exact this
    have a2 : ((k * stepT * (ent k).2 / 2 ^ 64 : ℕ) : ℝ) ≤ th k * (2 ^ 64 * Real.sin (th k) + (8 * k + 1)) := by
      refine d2.trans ?_
      rw [show ((2 ^ 64 : ℕ) : ℝ) = 2 ^ 64 by norm_num, div_le_iff₀ (by norm_num)]; push_cast
      calc (k * stepT * (ent k).2 : ℝ) ≤ (th k * 2 ^ 64) * (2 ^ 64 * Real.sin (th k) + (8 * k + 1)) := mul_le_mul a1 (by linarith [b'.2]) (Nat.cast_nonneg _) (by positivity)
        _ = _ := by ring
    have a3 : th k * (8 * k + 1) ≤ 2 * 2 ^ 20 := (mul_le_mul_of_nonneg_right t1 (ek_nn k)).trans (mul_le_mul_of_nonneg_left n zero_le_two)
    generalize k * stepT * (ent k).2 / 2 ^ 64 = w at *
    rcases le_total (2 ^ 34) ((ent k).1 + w) with h1 | h1
    · rw [Nat.cast_sub h1, Nat.cast_add, show ((2 ^ 34 : ℕ) : ℝ) = 2 ^ 34 by norm_num]
      rw [show 2 ^ 30 * (Real.cos (th k) + th k * Real.sin (th k)) * 2 ^ 34 = 2 ^ 64 * Real.cos (th k) + th k * (2 ^ 64 * Real.sin (th k)) by ring]
      rw [mul_add] at a2
      have b2 := b.2
      have : (2 : ℝ) ^ 20 + 2 * 2 ^ 20 ≤ 2 ^ 34 := by norm_num
      linarith
    · rw [Nat.sub_eq_zero_of_le h1]; simp only [Nat.cast_zero]; positivity

/-! ### Angles found in the table -/
theorem arcU_th {k : ℕ} (hk : k ≤ NT) : arcU (Real.cos (th k)) = k * 65536 := by
  have := Real.pi_pos
  rw [arcU, Real.arccos_cos (th_nn k) ((th_le hk).trans (by linarith)), ha, th, NTv]; field_simp; norm_num; ring
theorem arcU_anti {x y : ℝ} (h : x ≤ y) : arcU y ≤ arcU x := by
  have := Real.pi_pos
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Real.arccos_le_arccos h) this.le) (by norm_num [ha])
theorem arcU_nn (x : ℝ) : 0 ≤ arcU x := mul_nonneg (by norm_num [ha]) (div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le)

/-- `cos θ ≤ X` -/
theorem idxUp_ok {T : Tab} (hT : TabOK T) (X : ℕ) : idxUp T X ≤ NT ∧ 2 ^ 30 * Real.cos (th (idxUp T X)) ≤ X := by
  have g : ∀ k, (decide (k ≤ NT) && decide (T.cu[k]! ≤ X)) = true → k ≤ NT ∧ 2 ^ 30 * Real.cos (th k) ≤ X := fun k h => by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, (hT.cu k h.1).trans (by exact_mod_cast h.2)⟩
  unfold idxUp; dsimp only
  generalize acosIdx X = k
  split_ifs with h1 h2 h3
  · exact g _ h1
  · exact g _ h2
  · exact g _ h3
  · refine ⟨le_rfl, ?_⟩; rw [th_NT, Real.cos_pi_div_two]; simp
/-- `X ≤ cl ≤ cos θ` unless the index is 0 -/
theorem idxLo_ok {T : Tab} (X : ℕ) : idxLo T X ≤ NT ∧ (idxLo T X = 0 ∨ X ≤ T.cl[idxLo T X]!) := by
  unfold idxLo; dsimp only
  generalize acosIdx X = k
  split_ifs with h1 h2
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact ⟨h1.1, Or.inr h1.2⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; exact ⟨h2.2, Or.inr h2.1⟩
  · exact ⟨Nat.zero_le _, Or.inl rfl⟩
theorem idxUp_arc {T : Tab} (hT : TabOK T) {X : ℕ} {x : ℝ} (h : X ≤ 2 ^ 30 * x) : arcU x ≤ idxUp T X * 65536 := by
  have := idxUp_ok hT X
  rw [← arcU_th this.1]; exact arcU_anti (by linarith [this.2])
theorem idxLo_arc {T : Tab} (hT : TabOK T) {X : ℕ} {x : ℝ} (h : 2 ^ 30 * x ≤ X) : idxLo T X * 65536 ≤ arcU x := by
  have := idxLo_ok (T := T) X
  rcases this.2 with h0 | h0
  · rw [h0]; simpa using arcU_nn x
  · rw [← arcU_th this.1]
    have a := hT.cl _ this.1
    have b : (X : ℝ) ≤ T.cl[idxLo T X]! := by exact_mod_cast h0
    exact arcU_anti (by linarith)

/-- the tangent of arccos -/
theorem tangent {θ x : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2) (x0 : 0 ≤ x) (hx : x ≤ Real.cos θ + θ * Real.sin θ) :
    Real.arccos x ≤ θ + (Real.cos θ - x) / Real.sin θ := by
  have s0 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have key : Real.sin θ * (Real.arccos x - θ) ≤ Real.cos θ - x := by
    rcases le_total 1 x with h | h
    · rw [Real.arccos_of_one_le h]; linarith
    · set φ := Real.arccos x with hφ
      have cx : Real.cos φ = x := Real.cos_arccos (by linarith) h
      have p0 : 0 ≤ φ := Real.arccos_nonneg x
      have p1 : φ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.2 x0
      have con := strictConcaveOn_cos_Icc.concaveOn
      have mθ : θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, h1.le⟩
      have mφ : φ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, p1⟩
      rcases lt_trichotomy θ φ with hh | hh | hh
      · have := con.slope_le_of_hasDerivAt mθ mφ hh (Real.hasDerivAt_cos θ)
        rw [slope_def_field, div_le_iff₀ (by linarith)] at this; rw [← cx]; linarith
      · rw [← cx, ← hh]; simp
      · have := con.le_slope_of_hasDerivAt mφ mθ hh (Real.hasDerivAt_cos θ)
        rw [slope_def_field, le_div_iff₀ (by linarith)] at this; rw [← cx]; linarith
  have : (Real.arccos x - θ) ≤ (Real.cos θ - x) / Real.sin θ := by rw [le_div_iff₀ s0]; linarith
  linarith

/-- the chord of arccos -/
theorem chord_ge {α β x : ℝ} (h0 : 0 ≤ α) (h1 : α < β) (h2 : β ≤ Real.pi / 2) (hx : Real.cos β ≤ x) (hx' : x ≤ Real.cos α) :
    α + (β - α) / (Real.cos α - Real.cos β) * (Real.cos α - x) ≤ Real.arccos x := by
  have hp := Real.pi_pos
  have D : 0 < Real.cos α - Real.cos β := sub_pos.2 (Real.cos_lt_cos_of_nonneg_of_le_pi_div_two h0 h2 h1)
  have b0 : 0 ≤ Real.cos β := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) h2
  set t : ℝ := (Real.cos α - x) / (Real.cos α - Real.cos β) with ht
  have t0 : 0 ≤ t := div_nonneg (by linarith) D.le
  have t1 : t ≤ 1 := (div_le_one D).2 (by linarith)
  have mα : α ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have mβ : β ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, h2⟩
  have con := strictConcaveOn_cos_Icc.concaveOn.2 mα mβ (sub_nonneg.2 t1) t0 (sub_add_cancel 1 t)
  simp only [smul_eq_mul] at con
  have e : (1 - t) * Real.cos α + t * Real.cos β = x := by
    have : t * (Real.cos α - Real.cos β) = Real.cos α - x := div_mul_cancel₀ _ D.ne'
    linarith
  rw [e] at con
  have := Real.arccos_le_arccos con
  rw [Real.arccos_cos (by nlinarith) (by nlinarith)] at this
  refine le_trans (le_of_eq ?_) this
  rw [show (β - α) / (Real.cos α - Real.cos β) * (Real.cos α - x) = (β - α) * t by rw [ht]; ring]; ring
/-! ### The upper and the lower line -/
theorem sgn_err (neg : Bool) (sl d : ℕ) {τ t δ : ℝ} (ht : |t + sgn neg sl| ≤ 1) (h0 : 0 ≤ τ) (hd : |τ * sl - d| ≤ δ) : |-τ * t - sgn neg d| ≤ δ + τ := by
  have a : |-τ * (t + sgn neg sl)| ≤ τ := by
    rw [abs_mul, abs_neg, abs_of_nonneg h0]; exact mul_le_of_le_one_right h0 ht
  have b : |τ * sgn neg sl - sgn neg d| ≤ δ := by
    unfold sgn; split_ifs
    · exact hd
    · rw [show τ * -(sl : ℝ) - -(d : ℝ) = -(τ * sl - d) by ring, abs_neg]; exact hd
  have := abs_add_le (-τ * (t + sgn neg sl)) (τ * sgn neg sl - sgn neg d)
  rw [show -τ * t - sgn neg d = -τ * (t + sgn neg sl) + (τ * sgn neg sl - sgn neg d) by ring]
  linarith

theorem grad_err {G₁ G₂ e₁ e₂ : ℝ} {gb dc : ℕ} (hG : |G₁| + |G₂| ≤ (gb : ℝ) / 2 ^ 25) (h1 : |e₁| ≤ (dc : ℝ) / 2 ^ 25) (h2 : |e₂| ≤ (dc : ℝ) / 2 ^ 25) :
    |2 ^ 30 * (G₁ * e₁ + G₂ * e₂)| ≤ (gb * dc / 2 ^ 20 : ℝ) := by
  have a := abs_add_le (G₁ * e₁) (G₂ * e₂)
  rw [abs_mul G₁, abs_mul G₂] at a
  have d0 : (0 : ℝ) ≤ (dc : ℝ) / 2 ^ 25 := by positivity
  have b := mul_le_mul_of_nonneg_left h1 (abs_nonneg G₁)
  have c := mul_le_mul_of_nonneg_left h2 (abs_nonneg G₂)
  have d := mul_le_mul_of_nonneg_right hG d0
  rw [abs_mul (2 ^ 30), abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 30)]
  have e : (gb : ℝ) / 2 ^ 25 * ((dc : ℝ) / 2 ^ 25) * 2 ^ 30 = gb * dc / 2 ^ 20 := by ring
  rw [← e]; nlinarith

theorem fl (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b < ((a / b : ℕ) : ℝ) + 1 := by linarith [(natdiv (a := a) hb).1]

theorem sl_le {M : Mdl} {S : Set PQ} {c : PQ} {x : ℝ → PQ → ℝ} (h : MdlOK M S c x) (hS : S.Nonempty) : (M.sl : ℝ) ≤ M.V + 1 := by
  obtain ⟨t, G₁, G₂, h1, -, h2⟩ := h.ex
  obtain ⟨p, hp⟩ := hS
  have a := abs_le.1 (h2 1 (by norm_num) p hp).1
  have b := abs_le.1 (h2 (-1) (by norm_num) p hp).1
  have c := abs_le.1 h1
  unfold sgn at c; split_ifs at c <;> linarith [c.1, c.2, a.1, a.2, b.1, b.2]

theorem tanIdx_ok (T : Tab) (X hi : ℕ) : tanIdx T X hi = NT ∨ (0 < tanIdx T X hi ∧ tanIdx T X hi < NT ∧ hi ≤ T.z[tanIdx T X hi]!) := by
  have g : ∀ k K : ℕ, (tanIdx T X hi = if k < NT && hi ≤ T.z[k]! && 0 < k then k else if k + 1 + k / 256 < NT && hi ≤ T.z[k + 1 + k / 256]! then k + 1 + k / 256 else NT) →
      tanIdx T X hi = NT ∨ (0 < tanIdx T X hi ∧ tanIdx T X hi < NT ∧ hi ≤ T.z[tanIdx T X hi]!) := fun k _ h => by
    rw [h]; split_ifs with h1 h2
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact Or.inr ⟨h1.2, h1.1⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; exact Or.inr ⟨by omega, h2⟩
    · exact Or.inl rfl
  exact g _ 0 rfl

/-- the tangent in the units of the program -/
theorem arc_tan {T : Tab} (hT : TabOK T) {k : ℕ} (h0 : 0 < k) (hk : k < NT) {x : ℝ} (x0 : 0 ≤ x) (hx : 2 ^ 30 * x ≤ T.z[k]!) :
    arcU x ≤ k * 65536 + tsl k / 2 ^ 14 * (T.cu[k]! - 2 ^ 30 * x) := by
  have hp := Real.pi_pos
  have s0 := sin_pos hk.le h0
  have t0 : 0 < th k := by unfold th; rw [NTv]; have : (0 : ℝ) < k := by exact_mod_cast h0
                           positivity
  have t1 : th k < Real.pi / 2 := by
    have : (k : ℝ) < 98304 := by rw [← NTv]; exact_mod_cast hk
    unfold th; rw [NTv, div_lt_div_iff₀ (by norm_num) (by norm_num)]; nlinarith
  have := tangent t0 t1 x0 (by linarith [hT.z k hk h0])
  have a : arcU x ≤ k * 65536 + tsl k / 2 ^ 14 * (2 ^ 30 * Real.cos (th k) - 2 ^ 30 * x) := by
    rw [← arcU_th hk.le]
    unfold arcU tsl
    rw [Real.arccos_cos t0.le (by linarith)]
    have h := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right this hp.le) (by norm_num [ha] : (0 : ℝ) ≤ ha)
    refine h.trans (le_of_eq ?_)
    unfold ha; field_simp; ring
  have b := mul_le_mul_of_nonneg_left (hT.cu k hk.le) (by have := tsl_pos hk.le h0; positivity : 0 ≤ tsl k / 2 ^ 14)
  rw [mul_sub] at a ⊢; linarith

theorem z_le {T : Tab} (hT : TabOK T) {k : ℕ} (h0 : 0 < k) (hk : k < NT) : (T.z[k]! : ℝ) ≤ 2 ^ 30 * 1.6 := by
  have h := hT.z k hk h0
  have t0 := th_nn k
  have a := Real.sin_le_one (th k)
  have b : Real.cos (th k) ≤ Real.pi / 2 - th k := by rw [← Real.sin_pi_div_two_sub]; exact Real.sin_le (by linarith [th_le hk.le])
  have := Real.pi_lt_d2
  nlinarith

theorem upLine_ok {T : Tab} (hT : TabOK T) {M : Mdl} {S : Set PQ} {c : PQ} {x : ℝ → PQ → ℝ} (h : MdlOK M S c x)
    (h0 : ∀ ε ∈ Set.Icc (-1 : ℝ) 1, ∀ p ∈ S, 0 ≤ x ε p) (dc : ℕ) :
    AffUp S c dc (fun ε p => arcU (x ε p)) (upLine T M dc).1 (sgn M.neg (upLine T M dc).2) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨(upLine T M dc).1, sgn M.neg (upLine T M dc).2, 0, 0, fun _ _ _ hp => hp.elim, fun _ _ _ _ => by simp⟩
  have hsl := sl_le h hS
  obtain ⟨t, G₁, G₂, h1, h2, h3⟩ := h.ex
  unfold upLine; dsimp only
  rcases tanIdx_ok T M.X (M.X + M.V + M.Q) with hk | ⟨k0, kN, hz⟩
  · rw [if_pos hk]
    refine ⟨cHalf, 0, 0, 0, fun ε hε p hp => ?_, fun _ _ _ _ => ?_⟩
    · have := (Real.arccos_le_pi_div_two (x := x ε p)).2 (h0 ε hε p hp)
      have hp := Real.pi_pos
      have a : Real.arccos (x ε p) / Real.pi ≤ 1 / 2 := by rw [div_le_iff₀ hp]; linarith
      have : arcU (x ε p) ≤ ha * (1 / 2) := mul_le_mul_of_nonneg_left a (by norm_num [ha])
      refine this.trans (le_of_eq ?_); norm_num [ha, cHalf]
    · unfold sgn; split_ifs <;> simp
  · rw [if_neg kN.ne]
    generalize tanIdx T M.X (M.X + M.V + M.Q) = k at *
    have τ0 := tsl_pos kN.le k0
    have sl1 := hT.sg_lo k kN.le k0
    have sh1 := hT.sg_hi k kN.le k0
    have at1 := fun (y : ℝ) (hy : 0 ≤ y) => arc_tan hT k0 kN (x := y) hy
    have hz1 : (M.X + M.V + M.Q : ℝ) ≤ T.z[k]! := by exact_mod_cast hz
    have hz2 := hz1.trans (z_le hT k0 kN)
    generalize T.z[k]! = z at *
    generalize T.sg[k]! = s at *
    generalize T.cu[k]! = C at *
    generalize tsl k = τ at *
    have V0 : (0 : ℝ) ≤ M.V := Nat.cast_nonneg _
    have X0 : (0 : ℝ) ≤ M.X := Nat.cast_nonneg _
    have Q0 : (0 : ℝ) ≤ M.Q := Nat.cast_nonneg _
    have L0 : (0 : ℝ) ≤ M.sl := Nat.cast_nonneg _
    have s0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
    set τ' := τ / 2 ^ 14 with hτ'
    have τp : 0 ≤ τ' := by positivity
    set s' : ℝ := (s : ℝ) / 2 ^ 14 with hs'
    have ts : τ' ≤ s' := div_le_div_of_nonneg_right sl1 (by norm_num)
    have st : s' ≤ τ' + τ' / 2 ^ 30 + 2 / 2 ^ 14 := by
      have := div_le_div_of_nonneg_right sh1 (by norm_num : (0 : ℝ) ≤ 2 ^ 14)
      refine this.trans (le_of_eq ?_); rw [hτ']; ring
    have hd : |τ' * M.sl - ((s * M.sl / 16384 : ℕ) : ℝ)| ≤ 1 + 1.7 * τ' + 2 * M.sl / 2 ^ 14 := by
      have a := natdiv (a := s * M.sl) (b := 16384) (by norm_num)
      have e : ((s * M.sl : ℕ) : ℝ) / ((16384 : ℕ) : ℝ) = s' * M.sl := by rw [hs']; push_cast; ring
      rw [e] at a
      have a1 : τ' * M.sl ≤ s' * M.sl := mul_le_mul_of_nonneg_right ts L0
      have a2 := mul_le_mul_of_nonneg_right st L0
      have a3 : τ' / 2 ^ 30 * M.sl ≤ 1.7 * τ' := by
        have : (M.sl : ℝ) ≤ 2 ^ 30 * 1.7 := by linarith
        have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ τ' / 2 ^ 30)
        refine this.trans (le_of_eq ?_); ring
      have e2 : (τ' + τ' / 2 ^ 30 + 2 / 2 ^ 14) * M.sl = τ' * M.sl + τ' / 2 ^ 30 * M.sl + 2 * M.sl / 2 ^ 14 := by ring
      have e3 : 0 ≤ 2 * (M.sl : ℝ) / 2 ^ 14 := by positivity
      rw [abs_le]; constructor <;> linarith [a.1, a.2]
    refine ⟨k * 65536 + τ' * (C + M.Q - M.X), -τ' * t, -τ' * 2 ^ 30 * G₁, -τ' * 2 ^ 30 * G₂, fun ε hε p hp => ?_, fun e₁ e₂ he₁ he₂ => ?_⟩
    · obtain ⟨b1, b2⟩ := h3 ε hε p hp
      have b1 := abs_le.1 b1
      have b2 := abs_le.1 b2
      refine (at1 (x ε p) (h0 ε hε p hp) (by linarith [b1.2, b2.2])).trans ?_
      have := mul_le_mul_of_nonneg_left (by linarith [b2.1] : (C : ℝ) - 2 ^ 30 * x ε p ≤ C + M.Q - M.X - (t * ε + 2 ^ 30 * (G₁ * (p.1 - c.1) + G₂ * (p.2 - c.2)))) τp
      refine (add_le_add le_rfl this).trans (le_of_eq ?_); ring
    · have g := (abs_le.1 (grad_err h2 he₁ he₂)).1
      have g1 := mul_le_mul_of_nonneg_left g τp
      have g2 := sgn_err M.neg M.sl (s * M.sl / 16384) h1 τp hd
      set H : ℝ := M.gb * dc / 2 ^ 20 with hH
      have H0 : 0 ≤ H := by positivity
      have hE := fl (s * 5 + 3 * M.sl + s * (M.gb * dc / 1048576 + 1)) 16384 (by norm_num)
      have hG := fl (M.gb * dc) 1048576 (by norm_num)
      have hG' : H ≤ ((M.gb * dc / 1048576 : ℕ) : ℝ) + 1 := by refine le_trans (le_of_eq ?_) hG.le; rw [hH]; push_cast; ring
      have hE' : 5 * s' + 3 * M.sl / 2 ^ 14 + s' * H ≤ (((s * 5 + 3 * M.sl + s * (M.gb * dc / 1048576 + 1)) / 16384 : ℕ) : ℝ) + 1 := by
        refine le_trans ?_ hE.le
        have := mul_le_mul_of_nonneg_left hG' (by positivity : 0 ≤ s')
        push_cast at this ⊢
        rw [hs'] at this ⊢
        refine le_trans (add_le_add_right this _) (le_of_eq ?_); ring
      have hsH : τ' * H ≤ s' * H := mul_le_mul_of_nonneg_right ts H0
      have L1 : 0 ≤ (M.sl : ℝ) / 2 ^ 14 := by positivity
      generalize (s * 5 + 3 * M.sl + s * (M.gb * dc / 1048576 + 1)) / 16384 = E at *
      have L2 : 2 * (M.sl : ℝ) / 2 ^ 14 = 2 * ((M.sl : ℝ) / 2 ^ 14) := by ring
      have L3 : 3 * (M.sl : ℝ) / 2 ^ 14 = 3 * ((M.sl : ℝ) / 2 ^ 14) := by ring
      have tot : k * 65536 + τ' * (C + M.Q - M.X) + |-τ' * t - sgn M.neg (s * M.sl / 16384)| + -τ' * 2 ^ 30 * G₁ * e₁ + -τ' * 2 ^ 30 * G₂ * e₂ ≤
          k * 65536 + τ' * (C + M.Q - M.X) + 1 + 2.7 * τ' + 2 * ((M.sl : ℝ) / 2 ^ 14) + τ' * H := by
        have : -τ' * 2 ^ 30 * G₁ * e₁ + -τ' * 2 ^ 30 * G₂ * e₂ = -(τ' * (2 ^ 30 * (G₁ * e₁ + G₂ * e₂))) := by ring
        linarith
      refine tot.trans ?_
      split_ifs with hx
      · have hD := fl (s * (C + M.Q - M.X)) 16384 (by norm_num)
        have hx' : (M.X : ℝ) ≤ C + M.Q := by exact_mod_cast hx
        have e : ((s * (C + M.Q - M.X) : ℕ) : ℝ) / ((16384 : ℕ) : ℝ) = s' * (C + M.Q - M.X) := by
          rw [Nat.cast_mul, Nat.cast_sub hx, hs']; push_cast; ring
        rw [e] at hD
        have := mul_le_mul_of_nonneg_right ts (by linarith : (0 : ℝ) ≤ C + M.Q - M.X)
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul]; push_cast
        linarith
      · have hx' : (C + M.Q : ℝ) ≤ M.X := by exact_mod_cast (not_le.1 hx).le
        have hD := (natdiv (a := (s - 2) * (M.X - (C + M.Q))) (b := 16384) (by norm_num)).2
        have e : (((s - 2) * (M.X - (C + M.Q)) : ℕ) : ℝ) / ((16384 : ℕ) : ℝ) = ((s - 2 : ℕ) : ℝ) / 2 ^ 14 * (M.X - (C + M.Q)) := by
          rw [Nat.cast_mul, Nat.cast_sub (not_le.1 hx).le]; push_cast; ring
        rw [e] at hD
        have a1 : ((s - 2 : ℕ) : ℝ) / 2 ^ 14 ≤ τ' + τ' / 2 ^ 30 := by
          rcases le_total 2 s with h2 | h2
          · rw [Nat.cast_sub h2, sub_div]; push_cast; linarith
          · rw [Nat.sub_eq_zero_of_le h2]; simp only [Nat.cast_zero, zero_div]; positivity
        have a2 := mul_le_mul_of_nonneg_right a1 (by linarith : (0 : ℝ) ≤ M.X - (C + M.Q))
        have a3 : τ' / 2 ^ 30 * (M.X - (C + M.Q)) ≤ 1.6 * τ' := by
          have := mul_le_mul_of_nonneg_left (by linarith [(Nat.cast_nonneg C : (0 : ℝ) ≤ C)] : (M.X - (C + M.Q) : ℝ) ≤ 2 ^ 30 * 1.6) (by positivity : 0 ≤ τ' / 2 ^ 30)
          refine this.trans (le_of_eq ?_); ring
        refine le_trans ?_ (cast_sub_le' _ _)
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add]; push_cast
        linarith

theorem chord_ok {T : Tab} (hT : TabOK T) {lo hi : ℕ} (h : (chord T lo hi).1 ≠ 0) :
    ∃ σ : ℝ, 0 ≤ σ ∧ ((chord T lo hi).2 : ℝ) / 2 ^ 14 ≤ σ ∧ hi ≤ T.cl[(chord T lo hi).1]! ∧
      ∀ x : ℝ, lo ≤ 2 ^ 30 * x → 2 ^ 30 * x ≤ hi → (chord T lo hi).1 * 65536 + ((chord T lo hi).2 : ℝ) / 2 ^ 14 * (T.cl[(chord T lo hi).1]! - 2 ^ 30 * x) ≤ arcU x := by
  unfold chord at h ⊢; dsimp only at h ⊢
  have hu := idxUp_ok hT lo
  have hl := idxLo_ok (T := T) hi
  generalize idxUp T lo = i at *
  generalize idxLo T hi = j at *
  split_ifs at h ⊢ with hc
  swap; · exact absurd rfl h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hij, j0⟩ := hc
  have hi1 : hi ≤ T.cl[j]! := hl.2.resolve_left j0.ne'
  have ang : th j < th i := by rw [th_eq, th_eq]; exact mul_lt_mul_of_pos_right (by exact_mod_cast hij) ust0
  have hD := sub_pos.2 (Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (th_nn j) (th_le hu.1) ang)
  have hp := Real.pi_pos
  set σ : ℝ := 65536 * ((i : ℝ) - j) / (2 ^ 30 * Real.cos (th j) - 2 ^ 30 * Real.cos (th i)) with hσ
  have hij' : (0 : ℝ) < (i : ℝ) - j := sub_pos.2 (by exact_mod_cast hij)
  have D' : 0 < 2 ^ 30 * Real.cos (th j) - 2 ^ 30 * Real.cos (th i) := by linarith
  have σ0 : 0 ≤ σ := by positivity
  have cj := hT.cl j hl.1
  have sσ : (((i - j) * 1073741824 / (T.cl[j]! + 2 - T.cl[i]!) : ℕ) : ℝ) / 2 ^ 14 ≤ σ := by
    have g : (2 ^ 30 * Real.cos (th j) - 2 ^ 30 * Real.cos (th i) : ℝ) ≤ ((T.cl[j]! + 2 - T.cl[i]! : ℕ) : ℝ) := by
      refine le_trans ?_ (cast_sub_le' _ _)
      have a := hT.cu j hl.1
      have b : (T.cu[j]! : ℝ) ≤ T.cl[j]! + 2 := by exact_mod_cast hT.gap j hl.1
      push_cast; linarith [hT.cl i hu.1]
    refine (div_le_div_of_nonneg_right Nat.cast_div_le (by norm_num)).trans ?_
    rw [Nat.cast_mul, Nat.cast_sub hij.le, hσ, div_div, div_le_div_iff₀ (mul_pos (D'.trans_le g) (by norm_num)) D']
    have := mul_le_mul_of_nonneg_left g hij'.le
    push_cast at this ⊢; linarith
  refine ⟨σ, σ0, sσ, hi1, fun x h1 h2 => ?_⟩
  have hi2 : (hi : ℝ) ≤ T.cl[j]! := by exact_mod_cast hi1
  have key := chord_ge (th_nn j) ang (th_le hu.1) (x := x) (by linarith [hu.2]) (by linarith)
  have key2 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right key hp.le) (by norm_num [ha] : (0 : ℝ) ≤ ha)
  have e : ha * ((th j + (th i - th j) / (Real.cos (th j) - Real.cos (th i)) * (Real.cos (th j) - x)) / Real.pi) = j * 65536 + σ * (2 ^ 30 * Real.cos (th j) - 2 ^ 30 * x) := by
    rw [hσ, ← mul_sub, ← mul_sub]
    unfold ha th; rw [NTv]
    unfold th at hD; rw [NTv] at hD
    field_simp; ring
  rw [e] at key2
  refine le_trans (add_le_add le_rfl ?_) key2
  exact mul_le_mul sσ (by linarith) (by linarith) σ0

theorem loLine_ok {T : Tab} (hT : TabOK T) {M : Mdl} {S : Set PQ} {c : PQ} {x : ℝ → PQ → ℝ} (h : MdlOK M S c x) (dc : ℕ)
    (hne : (loLine T M dc).1 ≠ 0) :
    AffLo S c dc (fun ε p => arcU (x ε p)) (loLine T M dc).1 (sgn M.neg (loLine T M dc).2) ∧ (loLine T M dc).2 ≤ (loLine T M dc).1 := by
  unfold loLine at hne ⊢; dsimp only at hne ⊢
  split_ifs at hne ⊢ with q1 q2 q3
  · exact absurd rfl hne
  · exact absurd rfl hne
  · exact absurd rfl hne
  refine ⟨?_, by dsimp only; omega⟩
  obtain ⟨σ, σ0, sσ, hi1, key⟩ := chord_ok hT q2
  obtain ⟨t, G₁, G₂, h1, h2, h3⟩ := h.ex
  generalize (chord T (M.X - M.V - M.Q) (M.X + M.V + M.Q)).1 = k at *
  generalize (chord T (M.X - M.V - M.Q) (M.X + M.V + M.Q)).2 = s at *
  generalize T.cl[k]! = C at *
  set s' : ℝ := (s : ℝ) / 2 ^ 14 with hs'
  have s0 : 0 ≤ s' := by positivity
  have hlo : ((M.X - M.V - M.Q : ℕ) : ℝ) = M.X - M.V - M.Q := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  have hd : |s' * M.sl - ((s * M.sl / 16384 : ℕ) : ℝ)| ≤ 1 := by
    have a := natdiv (a := s * M.sl) (b := 16384) (by norm_num)
    have e : ((s * M.sl : ℕ) : ℝ) / ((16384 : ℕ) : ℝ) = s' * M.sl := by rw [hs']; push_cast; ring
    rw [e] at a
    rw [abs_le]; constructor <;> linarith [a.1, a.2]
  refine ⟨k * 65536 + s' * (C - M.X - M.Q), -s' * t, -s' * 2 ^ 30 * G₁, -s' * 2 ^ 30 * G₂, fun ε hε p hp => ?_, fun e₁ e₂ he₁ he₂ => ?_⟩
  · obtain ⟨b1, b2⟩ := h3 ε hε p hp
    have b1 := abs_le.1 b1
    have b2 := abs_le.1 b2
    refine le_trans ?_ (key (x ε p) (by rw [hlo]; linarith [b1.1, b2.1]) (by push_cast; linarith [b1.2, b2.2]))
    have := mul_le_mul_of_nonneg_left (by linarith [b2.2] : (C : ℝ) - M.X - M.Q - (t * ε + 2 ^ 30 * (G₁ * (p.1 - c.1) + G₂ * (p.2 - c.2))) ≤ C - 2 ^ 30 * x ε p) s0
    refine le_trans (le_of_eq ?_) (add_le_add le_rfl this); ring
  · have g := (abs_le.1 (grad_err h2 he₁ he₂)).2
    have g1 := mul_le_mul_of_nonneg_left g s0
    have g2 := sgn_err M.neg M.sl (s * M.sl / 16384) h1 s0 hd
    set H : ℝ := M.gb * dc / 2 ^ 20 with hH
    have hE := fl (s * (M.gb * dc / 1048576 + 2)) 16384 (by norm_num)
    have hG := fl (M.gb * dc) 1048576 (by norm_num)
    have hG' : H + 1 ≤ ((M.gb * dc / 1048576 + 2 : ℕ) : ℝ) := by
      have : H ≤ ((M.gb * dc / 1048576 : ℕ) : ℝ) + 1 := by refine le_trans (le_of_eq ?_) hG.le; rw [hH]; push_cast; ring
      push_cast at this ⊢; linarith
    have hE' : s' * (H + 1) ≤ ((s * (M.gb * dc / 1048576 + 2) / 16384 : ℕ) : ℝ) + 1 := by
      refine le_trans ?_ hE.le
      have := mul_le_mul_of_nonneg_left hG' s0
      rw [hs'] at this ⊢
      refine this.trans (le_of_eq ?_); push_cast; ring
    have hV := (natdiv (a := s * (C - (M.X + M.Q))) (b := 16384) (by norm_num)).2
    have eV : ((s * (C - (M.X + M.Q)) : ℕ) : ℝ) / ((16384 : ℕ) : ℝ) = s' * (C - M.X - M.Q) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega), hs']; push_cast; ring
    rw [eV] at hV
    generalize s * (M.gb * dc / 1048576 + 2) / 16384 = E at *
    dsimp only
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, Nat.cast_add]; push_cast
    have : -s' * 2 ^ 30 * G₁ * e₁ + -s' * 2 ^ 30 * G₂ * e₂ = -(s' * (2 ^ 30 * (G₁ * e₁ + G₂ * e₂))) := by ring
    linarith
end SigmaFifteen.One
