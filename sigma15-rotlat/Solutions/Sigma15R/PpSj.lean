import Solutions.Sigma15R.PpT
import Solutions.Sigma15R.PpSi
/-! # Polynomial side: Horner's rule with truncated polynomials -/
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace SigmaFifteen.FarR.Pair.Pp
open Finset

/-! ### Machine integers with real bounds -/
/-- the value as a real number -/
def vr (x : Int64) : ℝ := (x.toInt : ℝ)
theorem toInt_real {x : Int64} {N : ℝ} (h : |vr x| ≤ N) (hN : N < 9223372036854775808) : |x.toInt| < 9223372036854775808 := by
  have : |((x.toInt : ℤ) : ℝ)| < ((9223372036854775808 : ℤ) : ℝ) := by push_cast; exact h.trans_lt hN
  exact_mod_cast this
theorem vr_add {x y : Int64} {M N : ℝ} (hx : |vr x| ≤ M) (hy : |vr y| ≤ N) (h : M + N < 9223372036854775808) : vr (x + y) = vr x + vr y ∧ |vr (x + y)| ≤ M + N := by
  have a : |vr x + vr y| ≤ M + N := (abs_add_le _ _).trans (add_le_add hx hy)
  have e : (x + y).toInt = x.toInt + y.toInt := by
    have : |((x.toInt + y.toInt : ℤ) : ℝ)| < ((9223372036854775808 : ℤ) : ℝ) := by push_cast; exact a.trans_lt h
    have : |x.toInt + y.toInt| < 9223372036854775808 := by exact_mod_cast this
    rw [abs_lt] at this
    rw [Int64.toInt_add]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have e : vr (x + y) = vr x + vr y := by unfold vr; rw [e]; push_cast; rfl
  exact ⟨e, by rw [e]; exact a⟩
theorem vr_sub {x y : Int64} {M N : ℝ} (hx : |vr x| ≤ M) (hy : |vr y| ≤ N) (h : M + N < 9223372036854775808) : vr (x - y) = vr x - vr y ∧ |vr (x - y)| ≤ M + N := by
  have a : |vr x - vr y| ≤ M + N := (abs_sub _ _).trans (add_le_add hx hy)
  have e : (x - y).toInt = x.toInt - y.toInt := by
    have : |((x.toInt - y.toInt : ℤ) : ℝ)| < ((9223372036854775808 : ℤ) : ℝ) := by push_cast; exact a.trans_lt h
    have : |x.toInt - y.toInt| < 9223372036854775808 := by exact_mod_cast this
    rw [abs_lt] at this
    rw [Int64.toInt_sub]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have e : vr (x - y) = vr x - vr y := by unfold vr; rw [e]; push_cast; rfl
  exact ⟨e, by rw [e]; exact a⟩
theorem vr_mul {x y : Int64} {M N : ℝ} (hx : |vr x| ≤ M) (hy : |vr y| ≤ N) (h : M * N < 9223372036854775808) : vr (x * y) = vr x * vr y ∧ |vr (x * y)| ≤ M * N := by
  have a : |vr x * vr y| ≤ M * N := by rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have e : (x * y).toInt = x.toInt * y.toInt := by
    have : |((x.toInt * y.toInt : ℤ) : ℝ)| < ((9223372036854775808 : ℤ) : ℝ) := by push_cast; exact a.trans_lt h
    have : |x.toInt * y.toInt| < 9223372036854775808 := by exact_mod_cast this
    rw [abs_lt] at this
    rw [Int64.toInt_mul]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have e : vr (x * y) = vr x * vr y := by unfold vr; rw [e]; push_cast; rfl
  exact ⟨e, by rw [e]; exact a⟩
/-- shift: floor -/
theorem vr_shr (x : Int64) (k : ℕ) (hk : k < 64) : vr (x >>> Int64.ofNat k) ≤ vr x / 2 ^ k ∧ vr x / 2 ^ k < vr (x >>> Int64.ofNat k) + 1 := by
  unfold vr; rw [SigmaFifteen.Sx.I.shr_t _ _ hk]
  have := idiv x.toInt (b := 2 ^ k) (by positivity)
  push_cast at this; exact this
theorem floor_abs {w z N : ℝ} (hw : ∃ m : ℤ, w = m) (hN : ∃ m : ℤ, N = m) (a : w ≤ z) (b : z < w + 1) (h : |z| ≤ N) : |w| ≤ N := by
  obtain ⟨m, rfl⟩ := hw; obtain ⟨n, rfl⟩ := hN
  have h := abs_le.1 h
  have : ((-n : ℤ) : ℝ) < ((m + 1 : ℤ) : ℝ) := by push_cast; linarith [h.1]
  have : -n < m + 1 := by exact_mod_cast this
  have : ((-n : ℤ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : -n ≤ m)
  push_cast at this
  exact abs_le.2 ⟨by linarith, by linarith [h.2]⟩
theorem vr_int (x : Int64) : ∃ m : ℤ, vr x = m := ⟨_, rfl⟩

/-- `m19` -/
theorem m19_v {x y : Int64} {M N : ℝ} (hx : |vr x| ≤ M) (hy : |vr y| ≤ N) (h : M * N < 9223372036854775808) :
    vr (m19 x y) ≤ vr x * vr y / 2 ^ 19 ∧ vr x * vr y / 2 ^ 19 < vr (m19 x y) + 1 := by
  obtain ⟨e, -⟩ := vr_mul hx hy h
  have := vr_shr (x * y) 19 (by norm_num); rw [e] at this; exact this
theorem m19_b {x y : Int64} {M : ℤ} {N : ℤ} (hx : |vr x| ≤ M) (hy : |vr y| ≤ 786432) (h : (M : ℝ) * 786432 < 9223372036854775808) (hN : (M : ℝ) * 3 ≤ N * 2) : |vr (m19 x y)| ≤ N := by
  obtain ⟨a, b⟩ := m19_v hx hy h
  refine floor_abs (vr_int _) ⟨N, rfl⟩ a b ?_
  rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 19), div_le_iff₀ (by positivity)]
  exact (mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)).trans (by linarith)
theorem aa_v {x : Int64} {N : ℝ} (hx : |vr x| ≤ N) (h : N < 9223372036854775808) : vr (aa x) = |vr x| := by
  unfold aa
  have z : vr 0 = 0 := by unfold vr; simp
  split_ifs with k
  · have k := Int64.lt_iff_toInt_lt.1 k
    have : vr x < 0 := by unfold vr; exact_mod_cast k
    rw [(vr_sub (x := 0) (M := 0) (by rw [z, abs_zero]) hx (by linarith)).1, z, abs_of_neg this, zero_sub]
  · have k : ¬ x.toInt < (0 : Int64).toInt := fun a => k (Int64.lt_iff_toInt_lt.2 a)
    have : 0 ≤ vr x := by unfold vr; exact_mod_cast not_lt.1 k
    rw [abs_of_nonneg this]
theorem f42_v {x : Int64} (h : f42 x = true) : |vr x| ≤ 1099511627776 := by
  unfold f42 at h; rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, Int64.le_iff_toInt_le, Int64.le_iff_toInt_le] at h
  have e1 : (-1099511627776 : Int64).toInt = -1099511627776 := by decide
  have e2 : (1099511627776 : Int64).toInt = 1099511627776 := by decide
  rw [e1, e2] at h
  unfold vr; rw [abs_le]; constructor
  · exact_mod_cast h.1
  · exact_mod_cast h.2
theorem vr1 : vr 1 = 1 := by unfold vr; simp

/-- the third powers -/
theorem tri3_v {x y z : Int64} (hx : 0 ≤ vr x) (hx' : vr x ≤ 786432) (hy : 0 ≤ vr y) (hy' : vr y ≤ 786432) (hz : 0 ≤ vr z) (hz' : vr z ≤ 786432) :
    vr x * vr y * vr z / 2 ^ 27 ≤ vr (tri3 x y z) ∧ vr (tri3 x y z) ≤ 3623880000 := by
  have ax : |vr x| ≤ 786432 := by rw [abs_of_nonneg hx]; exact hx'
  have ay : |vr y| ≤ 786432 := by rw [abs_of_nonneg hy]; exact hy'
  have az : |vr z| ≤ 786432 := by rw [abs_of_nonneg hz]; exact hz'
  obtain ⟨e1, -⟩ := vr_mul ax ay (by norm_num)
  obtain ⟨a1, a2⟩ := vr_shr (x * y) 8 (by norm_num); rw [e1] at a1 a2
  have pxy := mul_nonneg hx hy
  have pxy' := mul_le_mul hx' hy' hy (by norm_num)
  set A := (x * y) >>> 8 with hA
  have a1 : vr A ≤ vr x * vr y / 2 ^ 8 := a1; have a2 : vr x * vr y / 2 ^ 8 < vr A + 1 := a2
  have bA : |vr A| ≤ 2415919104 := floor_abs (vr_int _) ⟨2415919104, by norm_num⟩ a1 a2 (by rw [abs_of_nonneg (by positivity)]; norm_num at pxy' ⊢; linarith)
  obtain ⟨e2, b2⟩ := vr_add bA (show |vr 1| ≤ 1 by rw [vr1, abs_one]) (by norm_num); rw [vr1] at e2
  obtain ⟨e3, -⟩ := vr_mul b2 az (by norm_num)
  obtain ⟨c1, c2⟩ := vr_shr ((A + 1) * z) 19 (by norm_num); rw [e3, e2] at c1 c2
  set B := ((A + 1) * z) >>> 19 with hB
  have c1 : vr B ≤ (vr A + 1) * vr z / 2 ^ 19 := c1; have c2 : (vr A + 1) * vr z / 2 ^ 19 < vr B + 1 := c2
  have pA : 0 ≤ vr A + 1 := by have : 0 ≤ vr x * vr y / 2 ^ 8 := by positivity
                               linarith
  have d1 : (vr A + 1) * vr z ≤ (2415919104 + 1) * 786432 := mul_le_mul (by linarith [(abs_le.1 bA).2]) hz' hz (by norm_num)
  have bB : |vr B| ≤ 3623879990 := floor_abs (vr_int _) ⟨3623879990, by norm_num⟩ c1 c2 (by rw [abs_of_nonneg (by positivity)]; norm_num at d1 ⊢; linarith)
  obtain ⟨e4, -⟩ := vr_add bB (show |vr 1| ≤ 1 by rw [vr1, abs_one]) (by norm_num); rw [vr1] at e4
  have eT : tri3 x y z = B + 1 := rfl
  rw [eT, e4]
  refine ⟨?_, by linarith [(abs_le.1 bB).2]⟩
  have := mul_le_mul_of_nonneg_right a2.le hz
  have k : vr x * vr y * vr z / 2 ^ 27 = vr x * vr y / 2 ^ 8 * vr z / 2 ^ 19 := by ring
  rw [k]; refine le_trans ?_ c2.le; exact div_le_div_of_nonneg_right this (by positivity)
theorem hD_v {h D : Int64} {t : ℝ} (hh : |vr h| ≤ 1099511627776) (h1 : t * 2 ^ 30 ≤ vr D) (h0 : 0 ≤ t) (h2 : vr D ≤ 3623880000) : |vr h| * t ≤ vr (hD h D) ∧ |vr (hD h D)| ≤ 3711000000000 := by
  have D0 : 0 ≤ vr D := le_trans (by positivity) h1
  have ea := aa_v hh (by norm_num)
  obtain ⟨a1, a2⟩ := vr_shr (aa h) 14 (by norm_num); rw [ea] at a1 a2
  set A := aa h >>> 14 with hA
  have a1 : vr A ≤ |vr h| / 2 ^ 14 := a1; have a2 : |vr h| / 2 ^ 14 < vr A + 1 := a2
  have bA : |vr A| ≤ 67108864 := floor_abs (vr_int _) ⟨67108864, by norm_num⟩ a1 a2 (by rw [abs_of_nonneg (by positivity)]; norm_num at hh ⊢; linarith)
  obtain ⟨e2, b2⟩ := vr_add bA (show |vr 1| ≤ 1 by rw [vr1, abs_one]) (by norm_num); rw [vr1] at e2
  have aD : |vr D| ≤ 3623880000 := by rw [abs_of_nonneg D0]; exact h2
  obtain ⟨e3, b3⟩ := vr_mul b2 aD (by norm_num)
  obtain ⟨c1, c2⟩ := vr_shr ((A + 1) * D) 16 (by norm_num); rw [e3, e2] at c1 c2
  rw [e3, e2] at b3
  set B := ((A + 1) * D) >>> 16 with hB
  have c1 : vr B ≤ (vr A + 1) * vr D / 2 ^ 16 := c1; have c2 : (vr A + 1) * vr D / 2 ^ 16 < vr B + 1 := c2
  have pA : 0 ≤ vr A + 1 := by have : 0 ≤ |vr h| / 2 ^ 14 := by positivity
                               linarith
  have bB : |vr B| ≤ 3710999999999 := floor_abs (vr_int _) ⟨3710999999999, by norm_num⟩ c1 c2 (by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 16), div_le_iff₀ (by positivity)]; exact b3.trans (by norm_num))
  obtain ⟨e4, b4⟩ := vr_add bB (show |vr 1| ≤ 1 by rw [vr1, abs_one]) (by norm_num); rw [vr1] at e4
  have eT : hD h D = B + 1 := rfl
  rw [eT]
  refine ⟨?_, b4.trans (by norm_num)⟩
  rw [e4]
  refine le_trans ?_ c2.le
  have := mul_le_mul a2.le h1 (by positivity) pA
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq (by ring)) this
end SigmaFifteen.FarR.Pair.Pp
