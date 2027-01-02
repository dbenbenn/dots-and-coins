import Solutions.Sigma15R.PrVp
import Solutions.Sigma15R.PrO
/-! # Pairs: the arithmetic of the polar covers (helpers of `PrV.lean`) -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.FarR.Pair
open MeasureTheory TM SigmaFourteen SigmaFourteen.Rotlat SigmaFifteen
open SigmaFifteen.FarR.OneB (I64)

/-- polar coordinates with a quarter turn -/
theorem polar_q {p : PQ} (hp : p ≠ 0) : ∃ (q : ℕ) (a : ℝ), q < 4 ∧ |a| ≤ 1 / 4 ∧ 0 < √(nsq p) ∧ p = circ (√(nsq p)) (Real.pi * (a + q / 2)) := by
  have s3 : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have s0 : (√3 : ℝ) ≠ 0 := by positivity
  let y : ℂ := ⟨p.1, √3 * p.2⟩
  have hy : ‖y‖ = √(nsq p) := by
    rw [Complex.norm_def, Complex.normSq_apply]; congr 1; simp only [y, nsq]; linear_combination p.2 ^ 2 * s3
  have y0 : y ≠ 0 := fun h => hp (by
    have h1 := congrArg Complex.re h; have h2 := congrArg Complex.im h
    simp only [y, Complex.zero_re, Complex.zero_im] at h1 h2
    ext
    · exact h1
    · exact (mul_eq_zero.1 h2).resolve_left s0)
  have c1 := Complex.norm_mul_cos_arg y
  have c2 := Complex.norm_mul_sin_arg y
  have pp := Real.pi_pos
  set θ := y.arg
  set m : ℤ := round (2 * θ / Real.pi)
  have hm := abs_sub_round (2 * θ / Real.pi)
  refine ⟨(m % 4).toNat, θ / Real.pi - m / 2, by omega, ?_, by rw [← hy]; exact norm_pos_iff.2 y0, ?_⟩
  · rw [show θ / Real.pi - (m : ℝ) / 2 = (2 * θ / Real.pi - m) / 2 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have : |2 * θ / Real.pi - m| ≤ 1 / 2 := hm
    linarith
  · have e : (((m % 4).toNat : ℕ) : ℝ) = m - 4 * ((m / 4 : ℤ) : ℝ) := by
      have h : ((m % 4).toNat : ℤ) = m - 4 * (m / 4) := by omega
      exact_mod_cast h
    have k : Real.pi * (θ / Real.pi - m / 2 + (((m % 4).toNat : ℕ) : ℝ) / 2) = θ - ((m / 4 : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [e]; field_simp; ring
    rw [k, ← hy]
    unfold circ
    rw [Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi, c1, c2]
    ext
    · rfl
    · simp only [y]; field_simp

theorem amax_le {P : TM} {t : Fin 4 → ℝ} {f : ℝ} (ht : Cube t) (h : Mem P t f) (ho : P.ok = true) : |f * 2 ^ 32| ≤ (amax P : ℝ) := by
  have u := h.le_hi ht ho; have l := h.lo_le ht ho
  unfold amax; push_cast
  have a := le_max_left (P.hi.z : ℝ) (-(P.lo.z : ℝ)); have b := le_max_right (P.hi.z : ℝ) (-(P.lo.z : ℝ))
  rw [abs_le]; constructor <;> linarith
/-- the range of a form in units `2^-32`, one unit `2^-26` wider -/
theorem range_64 {P : TM} {t : Fin 4 → ℝ} {f : ℝ} (ht : Cube t) (h : Mem P t f) (ho : P.ok = true) :
    ((64 * P.lo.z - 64 : ℤ) : ℝ) / 2 ^ 32 ≤ f ∧ f ≤ ((64 * P.hi.z + 64 : ℤ) : ℝ) / 2 ^ 32 := by
  have u := h.le_hi ht ho; have l := h.lo_le ht ho
  rw [div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  push_cast; constructor <;> linarith

theorem rad_le {p : PQ} {a b : ℤ} (h1 : |p.1 * 2 ^ 32| ≤ (a : ℝ)) (h2 : |p.2 * 2 ^ 32| ≤ (b : ℝ)) : √(nsq p) * 2 ^ 32 ≤ (rad a b : ℝ) := by
  unfold rad
  set n := (a * a + 3 * b * b).toNat with hn
  have hn' : ((n : ℕ) : ℝ) = a * a + 3 * b * b := by
    have : ((n : ℕ) : ℤ) = a * a + 3 * b * b := by rw [hn, Int.toNat_of_nonneg]; nlinarith [mul_self_nonneg a, mul_self_nonneg b]
    exact_mod_cast this
  have s : (n : ℝ) ≤ ((n.sqrt : ℕ) + 1 : ℝ) ^ 2 := by
    have := (Nat.lt_succ_sqrt n).le
    rw [sq]; exact_mod_cast this
  have q1 : (p.1 * 2 ^ 32) ^ 2 ≤ (a : ℝ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have q2 : (p.2 * 2 ^ 32) ^ 2 ≤ (b : ℝ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have e : √(nsq p) * 2 ^ 32 = √(nsq p * (2 ^ 32) ^ 2) := by rw [Real.sqrt_mul' _ (by positivity), Real.sqrt_sq (by positivity)]
  rw [e]
  refine Real.sqrt_le_iff.2 ⟨by simp only [Int.ofNat_eq_natCast]; positivity, ?_⟩
  simp only [Int.ofNat_eq_natCast]; push_cast
  refine le_trans ?_ s
  rw [hn']; unfold nsq; nlinarith

theorem rad_nn (a b : ℤ) : (0 : ℝ) ≤ (rad a b : ℝ) := by
  have : (0 : ℤ) ≤ rad a b := by unfold rad; exact add_nonneg (Int.natCast_nonneg _) (by norm_num)
  exact_mod_cast this
/-- the radius lies in the interval of the polar boxes -/
theorem rad_cov {u : ℝ} {R : ℤ} (h0 : 0 ≤ u) (h1 : u ≤ R) : |u - (((R + 1) / 2 : ℤ) : ℝ)| ≤ (((R + 1) / 2 : ℤ) : ℝ) := by
  have k : (R : ℝ) ≤ 2 * (((R + 1) / 2 : ℤ) : ℝ) := by exact_mod_cast (by omega : R ≤ 2 * ((R + 1) / 2))
  rw [abs_le]; constructor <;> linarith

theorem tile {a H : ℝ} {m : ℕ} (hm : 1 ≤ m) (H0 : 0 < H) (e : H * m = 2 ^ 30) (ha : |a| ≤ 1 / 4) : ∃ j < m, |a * 2 ^ 32 - ((2 * (j : ℝ) + 1) * H - 2 ^ 30)| ≤ H := by
  obtain ⟨a1, a2⟩ := abs_le.1 ha
  set v : ℝ := (a * 2 ^ 32 + 2 ^ 30) / (2 * H) with hv
  have v0 : 0 ≤ v := div_nonneg (by linarith) (by positivity)
  have ve : v * (2 * H) = a * 2 ^ 32 + 2 ^ 30 := by rw [hv]; field_simp
  have v1 : v ≤ m := by
    rw [hv, div_le_iff₀ (by positivity)]
    have : (m : ℝ) * (2 * H) = 2 * 2 ^ 30 := by rw [← e]; ring
    rw [this]; linarith
  clear_value v
  have fin : ∀ y : ℝ, y ≤ v → v ≤ y + 1 → |a * 2 ^ 32 - ((2 * y + 1) * H - 2 ^ 30)| ≤ H := fun y y1 y2 => by
    have p1 := mul_le_mul_of_nonneg_right y1 (by positivity : 0 ≤ 2 * H)
    have p2 := mul_le_mul_of_nonneg_right y2 (by positivity : 0 ≤ 2 * H)
    rw [ve] at p1 p2
    rw [abs_le]; constructor <;> linarith
  by_cases c : ⌊v⌋₊ < m
  · exact ⟨⌊v⌋₊, c, fin _ (Nat.floor_le v0) (Nat.lt_floor_add_one v).le⟩
  · refine ⟨m - 1, by omega, fin _ ?_ ?_⟩
    · have : (m : ℝ) ≤ ⌊v⌋₊ := by exact_mod_cast not_lt.1 c
      have := this.trans (Nat.floor_le v0)
      rw [Nat.cast_sub hm]; push_cast; linarith
    · rw [Nat.cast_sub hm]; push_cast; linarith

/-- the pieces of a quarter turn cover it -/
theorem ang_cov {a : ℝ} (ha : |a| ≤ 1 / 4) {n : ℕ} (hn : n ≤ 20) : ∃ j : ℕ, j < 2 ^ n ∧
    |a * 2 ^ 32 - (((2 * (j : ℤ) + 1) * (2 ^ 30 / ((2 ^ n : ℕ) : ℤ)) - 2 ^ 30 : ℤ) : ℝ)| ≤ ((2 ^ 30 / ((2 ^ n : ℕ) : ℤ) : ℤ) : ℝ) := by
  have mn : (1 : ℕ) ≤ 2 ^ n := Nat.one_le_two_pow
  have e : (2 ^ 30 : ℤ) / ((2 ^ n : ℕ) : ℤ) = 2 ^ (30 - n) := by
    refine Int.ediv_eq_of_eq_mul_left (by positivity) ?_
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add]; congr 1; omega
  rw [e]
  have hm : (2 : ℝ) ^ (30 - n) * ((2 ^ n : ℕ) : ℝ) = 2 ^ 30 := by rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add]; congr 1; omega
  obtain ⟨j, hj, k⟩ := tile mn (by positivity) hm ha
  refine ⟨j, hj, ?_⟩
  simpa only [Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_ofNat, Int.cast_one, Int.cast_natCast] using k

/-- membership in the lists of polar boxes -/
theorem mem_polBoxes (kd : ℕ → Kd) (R : ℤ) (n : ℕ) (c2 h2 c3 h3 : ℤ) {q j : ℕ} (hq : q < 4) (hj : j < 2 ^ n) :
    (⟨kd q, (R + 1) / 2, (R + 1) / 2, (2 * (j : ℤ) + 1) * (2 ^ 30 / ((2 ^ n : ℕ) : ℤ)) - 2 ^ 30, 2 ^ 30 / ((2 ^ n : ℕ) : ℤ), c2, h2, c3, h3⟩ : Bv) ∈ polBoxes kd R n c2 h2 c3 h3 := by
  unfold polBoxes
  exact List.mem_flatMap.2 ⟨q, List.mem_range.2 hq, List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩⟩
theorem mem_polBoxesW (kd : ℕ → Kd) (R : ℤ) (n : ℕ) (c0 h0 c1 h1 : ℤ) {q j : ℕ} (hq : q < 4) (hj : j < 2 ^ n) :
    (⟨kd q, c0, h0, c1, h1, (2 * (j : ℤ) + 1) * (2 ^ 30 / ((2 ^ n : ℕ) : ℤ)) - 2 ^ 30, 2 ^ 30 / ((2 ^ n : ℕ) : ℤ), (R + 1) / 2, (R + 1) / 2⟩ : Bv) ∈ polBoxesW kd R n c0 h0 c1 h1 := by
  unfold polBoxesW
  exact List.mem_flatMap.2 ⟨q, List.mem_range.2 hq, List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩⟩
end SigmaFifteen.FarR.Pair
