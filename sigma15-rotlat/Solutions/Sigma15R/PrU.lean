import Mathlib
import Solutions.Sigma15R.PrG
import Solutions.Sigma15R.PrUp
/-! # Affine forms of `√q`, `arctan y` and `√3 a`: soundness -/
set_option autoImplicit false
namespace SigmaFifteen.FarR.Pair
open SigmaFifteen.FarR.OneB (I64)
open SigmaFifteen.FarR.OneB.I64
open TM
namespace U
variable {t : Fin 4 → ℝ}

/-! ## The arctangent, real -/
theorem at_gen {p p' : ℝ → ℝ} (n : ℕ) (hp : ∀ x, HasDerivAt p (p' x) x) (h0 : p 0 = 0) (hb : ∀ x, |1 / (1 + x ^ 2) - p' x| ≤ x ^ n) {x : ℝ} (hx : 0 ≤ x) :
    |Real.arctan x - p x| ≤ x ^ (n + 1) / (n + 1) := by
  have n0 : (n : ℝ) + 1 ≠ 0 := by positivity
  have dq : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ (n + 1) / (n + 1)) (x ^ n) x := fun x => by
    have := (hasDerivAt_pow (n + 1) x).div_const ((n : ℝ) + 1)
    refine this.congr_deriv ?_
    rw [Nat.add_sub_cancel]; push_cast; field_simp
  have d1 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ (n + 1) / (n + 1) - (Real.arctan x - p x)) (x ^ n - (1 / (1 + x ^ 2) - p' x)) x := fun x => (dq x).sub ((Real.hasDerivAt_arctan x).sub (hp x))
  have d2 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ (n + 1) / (n + 1) + (Real.arctan x - p x)) (x ^ n + (1 / (1 + x ^ 2) - p' x)) x := fun x => (dq x).add ((Real.hasDerivAt_arctan x).sub (hp x))
  have m1 := monotone_of_deriv_nonneg (fun x => (d1 x).differentiableAt) (fun x => by rw [(d1 x).deriv]; linarith [(abs_le.1 (hb x)).2]) hx
  have m2 := monotone_of_deriv_nonneg (fun x => (d2 x).differentiableAt) (fun x => by rw [(d2 x).deriv]; linarith [(abs_le.1 (hb x)).1]) hx
  simp only [h0, Real.arctan_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow, zero_div, sub_zero, add_zero] at m1 m2
  exact abs_le.2 ⟨by linarith, by linarith⟩
theorem pw (n : ℕ) (c x : ℝ) : HasDerivAt (fun x : ℝ => c * x ^ (n + 1)) (c * ((n + 1 : ℕ) * x ^ n)) x := by
  simpa using (hasDerivAt_pow (n + 1) x).const_mul c
theorem at1 {x : ℝ} (hx : 0 ≤ x) : |Real.arctan x - x| ≤ x ^ 3 / 3 := by
  have := at_gen (p := fun x => x) (p' := fun _ => 1) 2 (fun x => hasDerivAt_id' x) rfl (fun x => by
    have : 1 / (1 + x ^ 2) - 1 = -(x ^ 2 / (1 + x ^ 2)) := by field_simp; ring
    rw [this, abs_neg, abs_of_nonneg (by positivity)]
    exact div_le_self (by positivity) (by nlinarith [sq_nonneg x])) hx
  norm_num at this ⊢; exact this
theorem at5 {x : ℝ} (hx : 0 ≤ x) : |Real.arctan x - (x - x ^ 3 / 3 + x ^ 5 / 5)| ≤ x ^ 7 / 7 := by
  have := at_gen (p := fun x => x - x ^ 3 / 3 + x ^ 5 / 5) (p' := fun x => 1 - x ^ 2 + x ^ 4) 6 (fun x => by
    have := ((pw 0 1 x).add (pw 2 (-1 / 3) x)).add (pw 4 (1 / 5) x)
    refine (this.congr_deriv (by push_cast; ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    simp only [Pi.add_apply]; ring) (by norm_num) (fun x => by
    have : 1 / (1 + x ^ 2) - (1 - x ^ 2 + x ^ 4) = -(x ^ 6 / (1 + x ^ 2)) := by field_simp; ring
    rw [this, abs_neg, abs_of_nonneg (by positivity)]
    exact div_le_self (by positivity) (by nlinarith [sq_nonneg x])) hx
  norm_num at this ⊢; exact this
theorem at11 {x : ℝ} (hx : 0 ≤ x) : |Real.arctan x - (x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7 + x ^ 9 / 9 - x ^ 11 / 11)| ≤ x ^ 13 / 13 := by
  have := at_gen (p := fun x => x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7 + x ^ 9 / 9 - x ^ 11 / 11) (p' := fun x => 1 - x ^ 2 + x ^ 4 - x ^ 6 + x ^ 8 - x ^ 10) 12 (fun x => by
    have := ((((pw 0 1 x).add (pw 2 (-1 / 3) x)).add (pw 4 (1 / 5) x)).add (pw 6 (-1 / 7) x)).add ((pw 8 (1 / 9) x).add (pw 10 (-1 / 11) x))
    refine (this.congr_deriv (by push_cast; ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    simp only [Pi.add_apply]; ring) (by norm_num) (fun x => by
    have : 1 / (1 + x ^ 2) - (1 - x ^ 2 + x ^ 4 - x ^ 6 + x ^ 8 - x ^ 10) = x ^ 12 / (1 + x ^ 2) := by field_simp; ring
    rw [this, abs_of_nonneg (by positivity)]
    exact div_le_self (by positivity) (by nlinarith [sq_nonneg x])) hx
  norm_num at this ⊢; exact this
theorem at1' (x : ℝ) : |Real.arctan x - x| ≤ |x| ^ 3 / 3 := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]; exact at1 h
  · have := at1 (neg_nonneg.2 h); rw [abs_of_nonpos h, ← abs_neg]; rw [Real.arctan_neg] at this; convert this using 2; ring
theorem at5' (x : ℝ) : |Real.arctan x - (x - x ^ 3 / 3 + x ^ 5 / 5)| ≤ |x| ^ 7 / 7 := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]; exact at5 h
  · have := at5 (neg_nonneg.2 h); rw [abs_of_nonpos h, ← abs_neg]; rw [Real.arctan_neg] at this; convert this using 2; ring
theorem at_sub {x y : ℝ} (h : 0 < 1 + x * y) : Real.arctan y - Real.arctan x = Real.arctan ((y - x) / (1 + x * y)) := by
  have := Real.arctan_add (x := y) (y := -x) (by nlinarith)
  rw [Real.arctan_neg] at this; rw [sub_eq_add_neg, this]; congr 1; congr 1 <;> ring
theorem at_abs (x : ℝ) : |Real.arctan x| ≤ |x| := by
  have k : ∀ x : ℝ, 0 ≤ x → Real.arctan x ≤ x := fun x hx => by
    have d : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x - Real.arctan x) (1 - 1 / (1 + x ^ 2)) x := fun x => (hasDerivAt_id' x).sub (Real.hasDerivAt_arctan x)
    have := monotone_of_deriv_nonneg (fun x => (d x).differentiableAt) (fun x => by
      rw [(d x).deriv, sub_nonneg]; exact div_le_one_of_le₀ (by nlinarith [sq_nonneg x]) (by positivity)) hx
    simp at this; exact this
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (Real.arctan_nonneg.2 h)]; exact k x h
  · have := k _ (neg_nonneg.2 h); rw [Real.arctan_neg] at this
    rw [abs_of_nonpos h, abs_of_nonpos (by rw [← neg_nonneg, ← Real.arctan_neg]; exact Real.arctan_nonneg.2 (neg_nonneg.2 h))]; exact this

/-- the table -/
theorem tab_real : |2 ^ 32 * Real.arctan (1 / 8) - 534100635| ≤ 6 / 10 ∧ |2 ^ 32 * Real.arctan (2 / 8) - 1052175346| ≤ 6 / 10 ∧ |2 ^ 32 * Real.arctan (3 / 8) - 1540908296| ≤ 6 / 10 ∧
    |2 ^ 32 * Real.arctan (4 / 8) - 1991351318| ≤ 6 / 10 ∧ |2 ^ 32 * Real.arctan (5 / 8) - 2399165791| ≤ 6 / 10 ∧ |2 ^ 32 * Real.arctan (6 / 8) - 2763816217| ≤ 6 / 10 ∧
    |2 ^ 32 * Real.arctan (7 / 8) - 3087351340| ≤ 6 / 10 ∧ |2 ^ 32 * Real.arctan 1 - 3373259426| ≤ 6 / 10 := by
  have a1 := at11 (x := 1 / 8) (by norm_num)
  have a2 := at11 (x := 8 / 66) (by norm_num)
  have a3 := at11 (x := 8 / 70) (by norm_num)
  have a4 := at11 (x := 8 / 76) (by norm_num)
  have a5 := at11 (x := 8 / 84) (by norm_num)
  have a6 := at11 (x := 8 / 94) (by norm_num)
  have a7 := at11 (x := 8 / 106) (by norm_num)
  have a8 := at11 (x := 8 / 120) (by norm_num)
  have b2 := at_sub (x := 1 / 8) (y := 2 / 8) (by norm_num)
  have b3 := at_sub (x := 2 / 8) (y := 3 / 8) (by norm_num)
  have b4 := at_sub (x := 3 / 8) (y := 4 / 8) (by norm_num)
  have b5 := at_sub (x := 4 / 8) (y := 5 / 8) (by norm_num)
  have b6 := at_sub (x := 5 / 8) (y := 6 / 8) (by norm_num)
  have b7 := at_sub (x := 6 / 8) (y := 7 / 8) (by norm_num)
  have b8 := at_sub (x := 7 / 8) (y := 1) (by norm_num)
  rw [show ((2 / 8 - 1 / 8) / (1 + 1 / 8 * (2 / 8)) : ℝ) = 8 / 66 by norm_num] at b2
  rw [show ((3 / 8 - 2 / 8) / (1 + 2 / 8 * (3 / 8)) : ℝ) = 8 / 70 by norm_num] at b3
  rw [show ((4 / 8 - 3 / 8) / (1 + 3 / 8 * (4 / 8)) : ℝ) = 8 / 76 by norm_num] at b4
  rw [show ((5 / 8 - 4 / 8) / (1 + 4 / 8 * (5 / 8)) : ℝ) = 8 / 84 by norm_num] at b5
  rw [show ((6 / 8 - 5 / 8) / (1 + 5 / 8 * (6 / 8)) : ℝ) = 8 / 94 by norm_num] at b6
  rw [show ((7 / 8 - 6 / 8) / (1 + 6 / 8 * (7 / 8)) : ℝ) = 8 / 106 by norm_num] at b7
  rw [show ((1 - 7 / 8) / (1 + 7 / 8 * 1) : ℝ) = 8 / 120 by norm_num] at b8
  generalize Real.arctan (8 / 66) = z2 at *
  generalize Real.arctan (8 / 70) = z3 at *
  generalize Real.arctan (8 / 76) = z4 at *
  generalize Real.arctan (8 / 84) = z5 at *
  generalize Real.arctan (8 / 94) = z6 at *
  generalize Real.arctan (8 / 106) = z7 at *
  generalize Real.arctan (8 / 120) = z8 at *
  generalize Real.arctan (1 / 8) = y1 at *
  generalize Real.arctan (2 / 8) = y2 at *
  generalize Real.arctan (3 / 8) = y3 at *
  generalize Real.arctan (4 / 8) = y4 at *
  generalize Real.arctan (5 / 8) = y5 at *
  generalize Real.arctan (6 / 8) = y6 at *
  generalize Real.arctan (7 / 8) = y7 at *
  generalize Real.arctan 1 = y8 at *
  rw [abs_le] at a1 a2 a3 a4 a5 a6 a7 a8
  norm_num at a1 a2 a3 a4 a5 a6 a7 a8
  obtain rfl : y2 = y1 + z2 := by linarith
  obtain rfl : y3 = y1 + z2 + z3 := by linarith
  obtain rfl : y4 = y1 + z2 + z3 + z4 := by linarith
  obtain rfl : y5 = y1 + z2 + z3 + z4 + z5 := by linarith
  obtain rfl : y6 = y1 + z2 + z3 + z4 + z5 + z6 := by linarith
  obtain rfl : y7 = y1 + z2 + z3 + z4 + z5 + z6 + z7 := by linarith
  obtain rfl : y8 = y1 + z2 + z3 + z4 + z5 + z6 + z7 + z8 := by linarith
  simp only [abs_le]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- the rest of first order of the arctangent: the part of second order has the sign `-σ`, `σ` the sign of `x` -/
theorem at_rest {x y u L m σ : ℝ} (s : σ * |x| = x) (hu : y = x + u) (hL : |u| ≤ L) (hm : 0 < m) (hM : m ≤ 1 + x * y) :
    ∃ p, 0 ≤ p ∧ p ≤ |x| * L ^ 2 / (1 + x ^ 2) / m ∧ |Real.arctan y - (Real.arctan x + u / (1 + x ^ 2) - σ * p)| ≤ (L / m) ^ 3 / 3 := by
  have M := hm.trans_le hM
  have X : 0 < 1 + x ^ 2 := by positivity
  have sL : u ^ 2 ≤ L ^ 2 := by rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg _) hL 2
  refine ⟨|x| * u ^ 2 / (1 + x ^ 2) / (1 + x * y), by positivity, by gcongr, ?_⟩
  have e := at_sub M
  have a := at1' ((y - x) / (1 + x * y))
  have k : (y - x) / (1 + x * y) = u / (1 + x ^ 2) - σ * (|x| * u ^ 2 / (1 + x ^ 2) / (1 + x * y)) := by
    rw [show σ * (|x| * u ^ 2 / (1 + x ^ 2) / (1 + x * y)) = (σ * |x|) * u ^ 2 / (1 + x ^ 2) / (1 + x * y) by ring, s]
    rw [div_eq_iff M.ne', sub_mul, div_mul_cancel₀ _ M.ne']; field_simp; rw [hu]; ring
  rw [← e] at a
  have b : |(y - x) / (1 + x * y)| ≤ L / m := by
    rw [abs_div, abs_of_pos M, hu]; have : |x + u - x| ≤ L := by simpa using hL
    exact div_le_div₀ ((abs_nonneg _).trans hL) this hm (by rw [← hu]; exact hM)
  have c := pow_le_pow_left₀ (abs_nonneg _) b 3
  have g : Real.arctan y - (Real.arctan x + u / (1 + x ^ 2) - σ * (|x| * u ^ 2 / (1 + x ^ 2) / (1 + x * y))) = Real.arctan y - Real.arctan x - (y - x) / (1 + x * y) := by rw [k]; ring
  rw [g]; linarith

/-! ## Machine numbers -/
theorem absR {N : ℕ} (x : I64 N) : |(x.z : ℝ)| ≤ N := by
  have := x.h; rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast this
theorem z_cutR {N : ℕ} {x lo hi : Int64} {h1 h2} (h : x.toInt.natAbs ≤ N) : (I64.cut N x lo hi h1 h2).z = x.toInt := by
  unfold I64.cut; rw [dif_pos]
  · rfl
  · rw [Int64.le_iff_toInt_le, Int64.le_iff_toInt_le, h1, h2]; omega
theorem z_lit {N : ℕ} (x : Int64) (h) {k : ℤ} (hk : x.toInt = k) : ((⟨x, h⟩ : I64 N).z : ℝ) = k := by rw [← hk]; rfl
theorem z_ft {a : ℕ} {x : I64 a} (h : ft x = true) : (cutB x.v).z = x.z := by unfold cutB; rw [dif_pos (show fit x.v = true from h)]; rfl
theorem rl_near (l : I64 BB) (k : I64 2147483648) : |(l.z : ℝ) * k.z / 2 ^ 30 - (rl l k).z| ≤ 1 / 2 := by
  have f := fl 30 ((l.mul k).add (⟨536870912, by decide⟩ : I64 536870912)) (by decide)
  rw [z_add, z_mul, Int.cast_add, Int.cast_mul, z_lit (N := 536870912) (k := 536870912) 536870912 (by decide) (by decide)] at f
  rw [show (rl l k).z = (shr 30 ((l.mul k).add (⟨536870912, by decide⟩ : I64 536870912)) (by decide)).z from rfl]
  push_cast at f
  rw [abs_le]; constructor <;> [(rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]); (rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)])] <;> norm_num at f ⊢ <;> linarith [f.1, f.2]

theorem stp_mem (ht : Cube t) {a : TM} {x f : ℝ} (ha : Mem a t x) (ok : Bool) (C : I64 T40) (k : I64 2147483648) (E : I64 T40)
    (h : a.ok = true → ok = true → |2 ^ 26 * f - (C.z + (2 ^ 26 * x - a.c.z) * (k.z / 2 ^ 30))| ≤ (E.z : ℝ)) : Mem (stp a ok C k E) t f := by
  unfold stp
  refine mk6_mem fun ho => ?_
  rw [Bool.and_eq_true] at ho
  have h := h ho.1 ho.2; have ha := ha ho.1
  have r0 := rl_near a.l0 k; have r1 := rl_near a.l1 k; have r2 := rl_near a.l2 k; have r3 := rl_near a.l3 k
  have fr := (fl 30 (a.r.mul (ab k)) (by decide)).2
  rw [z_mul, Int.cast_mul, abz] at fr
  have l := lin_le ht (a.l0.z * k.z / 2 ^ 30 - (rl a.l0 k).z) (a.l1.z * k.z / 2 ^ 30 - (rl a.l1 k).z) (a.l2.z * k.z / 2 ^ 30 - (rl a.l2 k).z) (a.l3.z * k.z / 2 ^ 30 - (rl a.l3 k).z)
  rw [z_add, z_add, Int.cast_add, Int.cast_add, z_lit (N := 3) (k := 3) 3 (by decide) (by decide)]
  have A : |(2 ^ 26 * x - ev a t) * (k.z / 2 ^ 30)| ≤ ((shr 30 (a.r.mul (ab k)) (by decide)).z : ℝ) + 1 := by
    rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 30)]
    refine (mul_le_mul_of_nonneg_right ha (by positivity)).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith
  have s1 := abs_add_le _ _ |>.trans (add_le_add h (abs_add_le _ _ |>.trans (add_le_add A l)))
  refine le_trans (le_of_eq ?_) (s1.trans ?_)
  · congr 1; unfold ev; ring
  · push_cast; linarith

/-! ## Times `√3` -/
theorem sq3 : 1859775393 ≤ 2 ^ 30 * √3 ∧ 2 ^ 30 * √3 ≤ 1859775393 + 2 / 5 := by
  have a : (17320508075 : ℝ) / 10 ^ 10 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have b : √3 ≤ (173205080757 : ℝ) / 10 ^ 11 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have a : (173205080756 : ℝ) / 10 ^ 11 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  norm_num at a b ⊢; constructor <;> linarith
theorem mem_s3TM (ht : Cube t) {A : TM} {a : ℝ} (hA : Mem A t a) : Mem (s3TM A) t (√3 * a) := by
  unfold s3TM
  refine stp_mem ht hA _ _ _ _ fun ho _ => ?_
  have d := hA.dev ht ho
  have r := rl_near A.c K3
  have f := (fl 30 ((ab A.c).add A.L) (by decide)).2
  rw [z_add, Int.cast_add, abz] at f
  have k : (K3.z : ℝ) = 1859775393 := by rw [z_lit (N := 2147483648) (k := 1859775393) 1859775393 (by decide) (by decide)]; norm_num
  rw [z_wk, z_wk, z_add, Int.cast_add, z_lit (N := 1) (k := 1) 1 (by decide) (by decide)]
  rw [k] at r ⊢
  have s := sq3
  have b : |2 ^ 26 * a| ≤ |(A.c.z : ℝ)| + (A.L).z := by have := abs_add_le (2 ^ 26 * a - A.c.z) (A.c.z : ℝ); rw [sub_add_cancel] at this; linarith
  have e : |2 ^ 26 * a * (√3 - 1859775393 / 2 ^ 30)| ≤ (|(A.c.z : ℝ)| + (A.L).z) * (2 / 5 / 2 ^ 30) := by
    rw [abs_mul]; refine mul_le_mul b ?_ (abs_nonneg _) ((abs_nonneg _).trans b)
    rw [abs_le]; norm_num at s ⊢; constructor <;> linarith [s.1, s.2]
  have T := abs_add_le _ _ |>.trans (add_le_add e r)
  have p : (0 : ℝ) ≤ (shr 30 ((ab A.c).add A.L) (by decide)).z := by
    rw [z_shr]; have : (0 : ℝ) ≤ (((ab A.c).add A.L).z : ℤ) := by rw [z_add, Int.cast_add, abz]; linarith [abs_nonneg (2 ^ 26 * a)]
    have : 0 ≤ ((ab A.c).add A.L).z := by exact_mod_cast this
    exact_mod_cast Int.ediv_nonneg this (by norm_num)
  refine le_trans (le_of_eq ?_) (T.trans ?_)
  · congr 1; ring
  · push_cast; norm_num at f ⊢; linarith

/-! ## The square root -/
theorem root_real {X y s R L N D0 m D h k : ℝ} (hs : 16777216 ≤ s) (hR : 0 ≤ R) (e : R ^ 2 = 2 ^ 26 * y) (hL : |y - X| ≤ L) (L29 : L ≤ 2 ^ 29) (hV : |X * 2 ^ 26 - s * s| ≤ s * 2)
    (hN : N = L * 2 ^ 26 + s * 2) (h0 : N ≤ s * D0) (hm : m = s * 2 - D0) (m0 : 0 < m) (hD : N ≤ m * D) (hh : D * D ≤ 4 * s * (h + 1)) (hk : |2 ^ 55 - s * k| ≤ s) :
    |R - (s - h - 1 + (y - X) * (k / 2 ^ 30))| ≤ h + 3 := by
  have sp : 0 < s := by linarith
  have N1 : |R - s| * (R + s) ≤ N := by
    have : |R - s| * (R + s) = |2 ^ 26 * (y - X) + (X * 2 ^ 26 - s * s)| := by nth_rw 1 [← abs_of_nonneg (by linarith : 0 ≤ R + s)]; rw [← abs_mul]; congr 1; linear_combination e
    rw [this]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 26)]; linarith
  have B0 : |R - s| ≤ D0 := by
    have : s * |R - s| ≤ s * D0 := by nlinarith [mul_nonneg (abs_nonneg (R - s)) hR]
    exact le_of_mul_le_mul_left this sp
  have B : |R - s| ≤ D := by
    have : m * |R - s| ≤ m * D := by nlinarith [mul_le_mul_of_nonneg_left (show m ≤ R + s by linarith [(abs_le.1 B0).1]) (abs_nonneg (R - s))]
    exact le_of_mul_le_mul_left this m0
  have Q : (R - s) ^ 2 ≤ 4 * s * (h + 1) := by
    have := pow_le_pow_left₀ (abs_nonneg _) B 2; rw [sq_abs] at this; nlinarith
  have Q0 := sq_nonneg (R - s)
  have W : |(y - X) * (2 ^ 55 - s * k)| ≤ 2 ^ 29 * s := by rw [abs_mul]; exact mul_le_mul (hL.trans L29) hk (abs_nonneg _) (by positivity)
  have key : 2 * s * (R - (s - h - 1 + (y - X) * (k / 2 ^ 30))) = 2 * ((y - X) * (2 ^ 55 - s * k)) / 2 ^ 30 + (X * 2 ^ 26 - s * s) - (R - s) ^ 2 + 2 * s * (h + 1) := by linear_combination e
  rw [abs_le] at W hV ⊢
  have s2 : 0 < 2 * s := by linarith
  constructor
  · refine le_of_mul_le_mul_left ?_ s2; rw [key]; norm_num at W ⊢; nlinarith [W.1, hV.1]
  · refine le_of_mul_le_mul_left ?_ s2; rw [key]; norm_num at W ⊢; nlinarith [W.2, hV.2]

theorem mem_bad (f : ℝ) : Mem TM.bad t f := fun h => by cases h
theorem leI {a : ℕ} {x : I64 a} {y : Int64} {k : ℤ} (hk : y.toInt = k) : (y ≤ x.v ↔ k ≤ x.z) ∧ (x.v ≤ y ↔ x.z ≤ k) := by
  rw [Int64.le_iff_toInt_le, Int64.le_iff_toInt_le, hk]; exact ⟨Iff.rfl, Iff.rfl⟩
theorem dv_lo {n m : ℕ} (x : I64 n) (y : I64 m) (hy) (hx : 0 ≤ x.z) : (y.z : ℝ) * (dv x y hy).z ≤ x.z ∧ 0 ≤ (dv x y hy).z := by
  rw [z_dv, Int.tdiv_eq_ediv_of_nonneg hx]
  have p := one_le_z y hy
  exact ⟨by exact_mod_cast Int.mul_ediv_self_le (by omega), Int.ediv_nonneg hx (by omega)⟩
theorem mem_sqrtAt (ht : Cube t) {Q : TM} {q : ℝ} (hQ : Mem Q t q) (hr : (4194304 : Int64) ≤ Q.lo.v ∧ Q.hi.v ≤ (1073741824 : Int64)) (s : I64 536870912) : Mem (sqrtAt Q s) t (Real.sqrt q) := by
  unfold sqrtAt
  simp only []
  split
  swap
  · exact mem_bad _
  rename_i hs
  split
  swap
  · exact mem_bad _
  rename_i hm
  refine stp_mem ht hQ _ _ _ _ fun ho hk => ?_
  simp only [Bool.and_eq_true] at hk
  obtain ⟨⟨f1, f2⟩, f3⟩ := hk
  have r1 := (leI (k := 4194304) (by decide)).1.1 hr.1
  have r2 := (leI (k := 1073741824) (by decide)).2.1 hr.2
  have s1 := (leI (k := 16777216) (by decide)).1.1 hs
  have d := hQ.dev ht ho
  have lo := hQ.lo_le ht ho
  have q0 : 0 ≤ q := by
    have : (4194304 : ℝ) ≤ (Q.lo).z := by exact_mod_cast r1
    linarith
  have L29 : ((Q.L).z : ℝ) ≤ 2 ^ 29 := by
    unfold TM.lo at r1; unfold TM.hi at r2; rw [z_sub] at r1; rw [z_add] at r2
    have : (Q.L).z ≤ 2 ^ 29 := by omega
    exact_mod_cast this
  have eS : (S1.z : ℝ) = 2 ^ 26 := by rw [z_lit (N := 67108864) (k := 67108864) 67108864 (by decide) (by decide)]; norm_num
  have e2 : (n2.z : ℝ) = 2 := by rw [z_lit (N := 2) (k := 2) 2 (by decide) (by decide)]; norm_num
  have e1 : (n1.z : ℝ) = 1 := by rw [z_lit (N := 1) (k := 1) 1 (by decide) (by decide)]; norm_num
  have e3 : ((⟨3, by decide⟩ : I64 3).z : ℝ) = 3 := by rw [z_lit (N := 3) (k := 3) 3 (by decide) (by decide)]; norm_num
  have eT : T55.z = 2 ^ 55 := by decide
  have h1 : (1 : Int64) ≤ s.v := Int64.le_trans (by decide) hs
  have k0 := tdv T55 s h1
  have k1 : (dv T55 s h1).z.natAbs ≤ 2147483648 := by
    rw [z_dv, eT, Int.natAbs_tdiv]
    calc _ ≤ (2 ^ 55 : ℤ).natAbs / 16777216 := Nat.div_le_div_left (by omega) (by norm_num)
      _ = _ := by norm_num
  have k2 : (I64.cut 2147483648 (dv T55 s h1).v (-2147483648) 2147483648).z = (dv T55 s h1).z := z_cutR k1
  have a0 := dv_up ((Q.L.mul S1).add (s.mul n2)) s h1
  have a1 := dv_up ((Q.L.mul S1).add (s.mul n2)) _ hm
  have m0 : (1 : ℝ) ≤ _ := toR hm
  rw [z_wk, z_wk, k2, z_sub, z_sub, z_add, z_ft f2]
  have F := (fl 2 (dv ((cutB ((dv ((Q.L.mul S1).add (s.mul n2)) _ hm).add n1).v).mul (cutB ((dv ((Q.L.mul S1).add (s.mul n2)) _ hm).add n1).v)) s h1) (by decide)).2
  have a2 := dv_up ((cutB ((dv ((Q.L.mul S1).add (s.mul n2)) _ hm).add n1).v).mul (cutB ((dv ((Q.L.mul S1).add (s.mul n2)) _ hm).add n1).v)) s h1
  rw [le_iff] at f3
  have f3 : (((ab ((Q.c.mul S1).sub (s.mul s)))).z : ℝ) ≤ (s.mul n2).z := by exact_mod_cast f3
  rw [abz] at f3
  rw [z_mul _ _ (by decide), z_ft f1] at a2
  simp only [z_add, z_sub, z_mul, Int.cast_add, Int.cast_sub, Int.cast_mul, eS, e1, e2, e3, eT] at *
  have s1' : (16777216 : ℝ) ≤ s.z := by exact_mod_cast s1
  refine root_real (L := (Q.L).z) (N := (Q.L).z * 2 ^ 26 + s.z * 2) (D := (dv ((Q.L.mul S1).add (s.mul n2)) _ hm).z + 1) (m := s.z * 2 - ((dv ((Q.L.mul S1).add (s.mul n2)) s h1).z + 1))
    s1' (by positivity) (by rw [mul_pow, Real.sq_sqrt q0]; ring) d L29 f3 rfl a0 rfl (by linarith) a1 ?_ ?_
  · refine a2.trans ?_
    have : ((dv ((cutB ((dv ((Q.L.mul S1).add (s.mul n2)) _ hm).add n1).v).mul (cutB ((dv ((Q.L.mul S1).add (s.mul n2)) _ hm).add n1).v)) s h1).z : ℝ) + 1 ≤ 4 * ((shr 2 (dv ((cutB ((dv ((Q.L.mul S1).add (s.mul n2)) _ hm).add n1).v).mul (cutB ((dv ((Q.L.mul S1).add (s.mul n2)) _ hm).add n1).v)) s h1) (by decide)).z + 1) := by
      have : (dv ((cutB ((dv ((Q.L.mul S1).add (s.mul n2)) _ hm).add n1).v).mul (cutB ((dv ((Q.L.mul S1).add (s.mul n2)) _ hm).add n1).v)) s h1).z + 1 ≤ 4 * ((shr 2 (dv ((cutB ((dv ((Q.L.mul S1).add (s.mul n2)) _ hm).add n1).v).mul (cutB ((dv ((Q.L.mul S1).add (s.mul n2)) _ hm).add n1).v)) s h1) (by decide)).z + 1) := by rw [z_shr]; omega
      exact_mod_cast this
    nlinarith
  · norm_num at k0 ⊢; exact k0.le
theorem mem_sqrtTM (ht : Cube t) {Q : TM} {q : ℝ} (hQ : Mem Q t q) : Mem (sqrtTM Q) t (Real.sqrt q) := by
  unfold sqrtTM
  split
  · rename_i hr; exact mem_sqrtAt ht hQ hr _
  · exact mem_bad _

/-! ## The arctangent of the center -/
theorem at8_val (i : I64 17) {k : ℕ} (hk : i.z = k) (h : k ≤ 16) : (at8 i).z = [-3373259426, -3087351340, -2763816217, -2399165791, -1991351318, -1540908296, -1052175346, -534100635, 0,
    534100635, 1052175346, 1540908296, 1991351318, 2399165791, 2763816217, 3087351340, (3373259426 : ℤ)].getD k 0 := by
  obtain ⟨v, hv⟩ := i
  have : v = Int64.ofInt k := by rw [← hk]; exact (ofInt_self v).symm
  subst this
  interval_cases k <;> rfl
theorem at8_near (j : I64 9) (h0 : -8 ≤ j.z) (h1 : j.z ≤ 8) : |((at8 (j.add (⟨8, by decide⟩ : I64 8))).z : ℝ) - 2 ^ 32 * Real.arctan (j.z / 8)| ≤ 6 / 10 := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, j.z + 8 = k := ⟨(j.z + 8).toNat, by omega⟩
  have e8 : (⟨8, by decide⟩ : I64 8).z = 8 := by decide
  have v := at8_val (j.add (⟨8, by decide⟩ : I64 8)) (k := k) (by rw [z_add, e8, hk]) (by omega)
  rw [v]
  have hj : j.z = k - 8 := by omega
  rw [hj]
  have k16 : k ≤ 16 := by omega
  have T := tab_real
  have ng : ∀ {a b : ℝ}, |2 ^ 32 * Real.arctan a - b| ≤ 6 / 10 → |(-b) - 2 ^ 32 * Real.arctan (-a)| ≤ 6 / 10 := fun h => by rw [Real.arctan_neg]; convert h using 2; ring
  have ps : ∀ {a b : ℝ}, |2 ^ 32 * Real.arctan a - b| ≤ 6 / 10 → |b - 2 ^ 32 * Real.arctan a| ≤ 6 / 10 := fun h => by rwa [abs_sub_comm]
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := T
  clear v hj hk h0 h1
  interval_cases k
  · convert ng t8 using 3 <;> norm_num
  · convert ng t7 using 3 <;> norm_num
  · convert ng t6 using 3 <;> norm_num
  · convert ng t5 using 3 <;> norm_num
  · convert ng t4 using 3 <;> norm_num
  · convert ng t3 using 3 <;> norm_num
  · convert ng t2 using 3 <;> norm_num
  · convert ng t1 using 3 <;> norm_num
  · norm_num
  · convert ps t1 using 3 <;> norm_num
  · convert ps t2 using 3 <;> norm_num
  · convert ps t3 using 3 <;> norm_num
  · convert ps t4 using 3 <;> norm_num
  · convert ps t5 using 3 <;> norm_num
  · convert ps t6 using 3 <;> norm_num
  · convert ps t7 using 3 <;> norm_num
  · convert ps t8 using 3 <;> norm_num

theorem pl_real {x u a w e f : ℝ} (hx : |x| ≤ 1 / 15) (hu : u ≤ x ^ 2 ∧ x ^ 2 < u + 1 / 2 ^ 32) (u0 : 0 ≤ u) (ha : a ≤ u * (858993459 / 2 ^ 32) ∧ u * (858993459 / 2 ^ 32) < a + 1 / 2 ^ 32) (hw : w = 1431655765 / 2 ^ 32 - a)
    (he : e ≤ w * u ∧ w * u < e + 1 / 2 ^ 32) (hf : f ≤ e * x ∧ e * x < f + 1 / 2 ^ 32) : |f - (x ^ 3 / 3 - x ^ 5 / 5)| ≤ 2 / 2 ^ 32 := by
  have x2 : x ^ 2 ≤ 1 / 225 := by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hx 2).trans (by norm_num)
  have u1 : u ≤ 1 / 225 := hu.1.trans x2
  have w1 : |w - (1 / 3 - u / 5)| ≤ 2 / 2 ^ 32 := by rw [hw, abs_le]; constructor <;> norm_num at ha ⊢ <;> linarith [ha.1, ha.2]
  have e1 : |w * u - (1 / 3 - u / 5) * u| ≤ 2 / 2 ^ 32 * (1 / 225) := by
    rw [← sub_mul, abs_mul]; exact mul_le_mul w1 (by rwa [abs_of_nonneg u0]) (abs_nonneg _) (by positivity)
  have e2 : |(1 / 3 - u / 5) * u - (1 / 3 - x ^ 2 / 5) * x ^ 2| ≤ 1 / 3 * (1 / 2 ^ 32) := by
    rw [show (1 / 3 - u / 5) * u - (1 / 3 - x ^ 2 / 5) * x ^ 2 = (1 / 3 - (u + x ^ 2) / 5) * (u - x ^ 2) by ring, abs_mul]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (by norm_num)
    · rw [abs_le]; constructor <;> linarith [sq_nonneg x]
    · rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
  have e3 : |e - (1 / 3 - x ^ 2 / 5) * x ^ 2| ≤ 2 / 2 ^ 32 := by
    rw [abs_le] at e1 e2 ⊢; constructor <;> norm_num at e1 e2 he ⊢ <;> linarith [e1.1, e1.2, e2.1, e2.2, he.1, he.2]
  have e4 : |e * x - (x ^ 3 / 3 - x ^ 5 / 5)| ≤ 2 / 2 ^ 32 * (1 / 15) := by
    rw [show e * x - (x ^ 3 / 3 - x ^ 5 / 5) = (e - (1 / 3 - x ^ 2 / 5) * x ^ 2) * x by ring, abs_mul]
    exact mul_le_mul e3 hx (abs_nonneg _) (by positivity)
  rw [abs_le] at e4 ⊢; constructor <;> norm_num at e4 hf ⊢ <;> linarith [e4.1, e4.2, hf.1, hf.2]
theorem fl32 {n : ℕ} (x : I64 n) (h) : ((shr 32 x h).z : ℝ) / 2 ^ 32 ≤ x.z / 2 ^ 32 / 2 ^ 32 ∧ (x.z : ℝ) / 2 ^ 32 / 2 ^ 32 < (shr 32 x h).z / 2 ^ 32 + 1 / 2 ^ 32 := by
  have f := fl 32 x h
  constructor
  · rw [div_le_div_iff_of_pos_right (by positivity), le_div_iff₀ (by positivity)]; linarith [f.1]
  · rw [← add_div, div_lt_div_iff_of_pos_right (by positivity), div_lt_iff₀ (by positivity)]; linarith [f.2]
theorem pl_near (d : I64 536870912) (hd : |(d.z : ℝ) / 2 ^ 32| ≤ 10 / 159) :
    |((pl d).z : ℝ) - 2 ^ 32 * Real.arctan (d.z / 2 ^ 32)| ≤ 5 := by
  unfold pl; simp only []
  have f1 := fl32 (d.mul d) (by decide)
  have f2 := fl32 ((shr 32 (d.mul d)).mul (⟨858993459, by decide⟩ : I64 858993459)) (by decide)
  have f3 := fl32 (((⟨1431655765, by decide⟩ : I64 1431655765).sub (shr 32 ((shr 32 (d.mul d)).mul (⟨858993459, by decide⟩ : I64 858993459)))).mul (shr 32 (d.mul d))) (by decide)
  have f4 := fl32 ((shr 32 (((⟨1431655765, by decide⟩ : I64 1431655765).sub (shr 32 ((shr 32 (d.mul d)).mul (⟨858993459, by decide⟩ : I64 858993459)))).mul (shr 32 (d.mul d)))).mul d) (by decide)
  have u0 : (0 : ℝ) ≤ (shr 32 (d.mul d) (by decide)).z / 2 ^ 32 := by
    have : 0 ≤ (shr 32 (d.mul d) (by decide)).z := by rw [z_shr, z_mul]; exact Int.ediv_nonneg (mul_self_nonneg _) (by norm_num)
    have : (0 : ℝ) ≤ (shr 32 (d.mul d) (by decide)).z := by exact_mod_cast this
    positivity
  have c1 : (⟨1431655765, by decide⟩ : I64 1431655765).z = 1431655765 := by decide
  have c2 : (⟨858993459, by decide⟩ : I64 858993459).z = 858993459 := by decide
  rw [z_wk, z_sub]
  rw [z_mul] at f1 f2 f3 f4
  rw [z_sub] at f3
  rw [c1] at f3
  rw [c2] at f2
  generalize shr 32 (((⟨1431655765, by decide⟩ : I64 1431655765).sub (shr 32 ((shr 32 (d.mul d)).mul (⟨858993459, by decide⟩ : I64 858993459)))).mul (shr 32 (d.mul d))) = E at *
  generalize shr 32 ((shr 32 (d.mul d)).mul (⟨858993459, by decide⟩ : I64 858993459)) = A at *
  generalize shr 32 (d.mul d) = U at *
  generalize shr 32 (E.mul d) = F at *
  push_cast at *
  have R := pl_real (x := d.z / 2 ^ 32) (u := U.z / 2 ^ 32) (a := A.z / 2 ^ 32) (w := (1431655765 - A.z) / 2 ^ 32) (e := E.z / 2 ^ 32) (f := F.z / 2 ^ 32) (hd.trans (by norm_num))
    (by convert f1 using 2 <;> ring) u0 (by convert f2 using 2 <;> ring) (by ring) (by convert f3 using 2 <;> ring) (by convert f4 using 2 <;> ring)
  have S := at5' (d.z / 2 ^ 32 : ℝ)
  have P : |(d.z : ℝ) / 2 ^ 32| ^ 7 / 7 ≤ 1 / 2 ^ 32 * 3 := by
    refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hd 7) (by norm_num)).trans ?_
    norm_num
  have e : (d.z : ℝ) - F.z - 2 ^ 32 * Real.arctan (d.z / 2 ^ 32) = -(2 ^ 32 * ((F.z / 2 ^ 32 - ((d.z / 2 ^ 32 : ℝ) ^ 3 / 3 - (d.z / 2 ^ 32 : ℝ) ^ 5 / 5)) - -(Real.arctan (d.z / 2 ^ 32) - (d.z / 2 ^ 32 - (d.z / 2 ^ 32 : ℝ) ^ 3 / 3 + (d.z / 2 ^ 32 : ℝ) ^ 5 / 5)))) + 0 := by
    ring
  have T : |F.z / 2 ^ 32 - ((d.z / 2 ^ 32 : ℝ) ^ 3 / 3 - (d.z / 2 ^ 32 : ℝ) ^ 5 / 5) - -(Real.arctan (d.z / 2 ^ 32) - (d.z / 2 ^ 32 - (d.z / 2 ^ 32 : ℝ) ^ 3 / 3 + (d.z / 2 ^ 32 : ℝ) ^ 5 / 5))| ≤ 2 / 2 ^ 32 + 1 / 2 ^ 32 * 3 :=
    (abs_sub _ _).trans (add_le_add R (by rw [abs_neg]; exact S.trans P))
  rw [e, add_zero, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 32)]
  refine (mul_le_mul_of_nonneg_left T (by positivity)).trans (by norm_num)

/-- the center -/
theorem j8_bd (X : I64 SS) : -8 ≤ (j8 X).z ∧ (j8 X).z ≤ 8 ∧ (X.z * 8 - (j8 X).z * 67108864).natAbs ≤ 33554432 ∧ 0 ≤ X.z * (j8 X).z := by
  have h := X.h
  have e : (j8 X).z = (X.z + 4194304) / 8388608 := by
    unfold j8; rw [z_wk, z_shr, z_add, show (⟨4194304, by decide⟩ : I64 4194304).z = 4194304 by decide]; norm_num
  have h : X.z.natAbs ≤ 67108864 := h
  refine ⟨by omega, by omega, by omega, ?_⟩
  rcases lt_trichotomy (j8 X).z 0 with k | k | k
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) k.le
  · rw [k, mul_zero]
  · exact mul_nonneg (by omega) k.le
theorem at_close {x y e : ℝ} (hx : |x| ≤ 1 / 15) (hy : |y| ≤ 1 / 15) (h : |y - x| ≤ e) : |Real.arctan y - Real.arctan x| ≤ e * (225 / 224) := by
  have p : |x * y| ≤ 1 / 15 * (1 / 15) := by rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) (by norm_num)
  have p := (abs_le.1 p).1
  have q : 224 / 225 ≤ 1 + x * y := by linarith
  rw [at_sub (by linarith)]
  refine (at_abs _).trans ?_
  rw [abs_div, abs_of_pos (by linarith : 0 < 1 + x * y), div_le_iff₀ (by linarith)]
  have := (abs_nonneg _).trans h
  nlinarith
theorem atC_near (X : I64 SS) : |((atC X).z : ℝ) - 2 ^ 26 * Real.arctan (X.z / 2 ^ 26)| ≤ 7 / 10 := by
  obtain ⟨j0, j1, jN, jX⟩ := j8_bd X
  have tb := at8_near (j8 X) j0 j1
  unfold atC; simp only []
  generalize j8 X = j at *
  have eS : S1.z = 67108864 := by decide
  have e8 : (⟨8, by decide⟩ : I64 8).z = 8 := by decide
  have eM : (⟨536870912, by decide⟩ : I64 536870912).z = 536870912 := by decide
  have e32 : n32.z = 4294967296 := by decide
  have eN : (I64.cut 33554432 ((X.mul (⟨8, by decide⟩ : I64 8)).sub (j.mul S1)).v (-33554432) 33554432).z = X.z * 8 - j.z * 67108864 := by
    have e : ((X.mul (⟨8, by decide⟩ : I64 8)).sub (j.mul S1)).z = X.z * 8 - j.z * 67108864 := by rw [z_sub, z_mul, z_mul, e8, eS]
    rw [z_cutR (by show ((X.mul (⟨8, by decide⟩ : I64 8)).sub (j.mul S1)).z.natAbs ≤ _; rw [e]; exact jN)]; exact e
  generalize I64.cut 33554432 ((X.mul (⟨8, by decide⟩ : I64 8)).sub (j.mul S1)).v (-33554432) 33554432 = N at *
  have eM : ((⟨536870912, by decide⟩ : I64 536870912).add (X.mul j)).z = 536870912 + X.z * j.z := by rw [z_add, z_mul, eM]
  generalize (⟨536870912, by decide⟩ : I64 536870912).add (X.mul j) = M at *
  have hM : (1 : Int64) ≤ M.v := by rw [(leI (k := 1) (by decide)).1, eM]; omega
  rw [dif_pos hM]
  have dn : (dv (N.mul n32) M hM).z.natAbs ≤ 268435456 := by
    rw [z_dv, Int.natAbs_tdiv, z_mul, e32, Int.natAbs_mul]
    calc _ ≤ 33554432 * 4294967296 / 536870912 := Nat.div_le_div (Nat.mul_le_mul (by rw [eN]; exact jN) (by norm_num)) (by omega) (by norm_num)
      _ = _ := by norm_num
  have ed : (I64.cut 536870912 (dv (N.mul n32) M hM).v (-536870912) 536870912).z = (dv (N.mul n32) M hM).z := z_cutR (dn.trans (by norm_num))
  have k0 := tdv (N.mul n32) M hM
  rw [z_mul, e32, ← ed] at k0
  rw [← ed] at dn
  generalize I64.cut 536870912 (dv (N.mul n32) M hM).v (-536870912) 536870912 = d at *
  have Mp : (536870912 : ℝ) ≤ M.z := by rw [eM]; exact_mod_cast (by omega : (536870912 : ℤ) ≤ 536870912 + X.z * j.z)
  have M0 : (0 : ℝ) < M.z := by linarith
  have Nb : |(N.z : ℝ)| ≤ 33554432 := absR N |>.trans (by norm_num)
  have db : |(d.z : ℝ) / 2 ^ 32| ≤ 1 / 16 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 32), div_le_iff₀ (by positivity)]
    have : |(d.z : ℝ)| ≤ 268435456 := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast dn
    refine this.trans (by norm_num)
  have δb : |(N.z : ℝ) / M.z| ≤ 1 / 16 := by rw [abs_div, abs_of_pos M0, div_le_iff₀ M0]; linarith
  have cl : |(d.z : ℝ) / 2 ^ 32 - N.z / M.z| ≤ 1 / 2 ^ 32 := by
    have : (d.z : ℝ) / 2 ^ 32 - N.z / M.z = -(((N.z * 4294967296 : ℤ) : ℝ) - M.z * d.z) / (2 ^ 32 * M.z) := by push_cast; field_simp; ring
    rw [this, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 32 * M.z), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [k0.le]
  have A := at_close (δb.trans (by norm_num)) (db.trans (by norm_num)) cl
  have P := pl_near d (db.trans (by norm_num))
  have jX' : (0 : ℝ) ≤ X.z * j.z := by exact_mod_cast jX
  have ad := at_sub (x := (j.z : ℝ) / 8) (y := (X.z : ℝ) / 2 ^ 26) (by rw [show (j.z : ℝ) / 8 * (X.z / 2 ^ 26) = X.z * j.z / (8 * 2 ^ 26) by ring]; positivity)
  have eδ : ((X.z : ℝ) / 2 ^ 26 - j.z / 8) / (1 + j.z / 8 * (X.z / 2 ^ 26)) = N.z / M.z := by
    have a : (N.z : ℝ) = 536870912 * (X.z / 2 ^ 26 - j.z / 8) := by rw [eN]; push_cast; ring
    have b : (M.z : ℝ) = 536870912 * (1 + j.z / 8 * (X.z / 2 ^ 26)) := by rw [eM]; push_cast; ring
    rw [a, b, mul_div_mul_left _ _ (by norm_num)]
  rw [eδ] at ad
  have f := fl 6 (((at8 (j.add (⟨8, by decide⟩ : I64 8))).add (pl d)).add (⟨32, by decide⟩ : I64 32)) (by decide)
  rw [z_wk]
  rw [z_add _ (⟨32, by decide⟩ : I64 32), z_add, show (⟨32, by decide⟩ : I64 32).z = 32 by decide] at f
  push_cast at f
  rw [abs_le] at *
  constructor <;> norm_num at A P f tb ⊢ <;> linarith [f.1, f.2, A.1, A.2, P.1, P.2, tb.1, tb.2]

/-! ## The arctangent -/
theorem atan_real {X y L n n' m k w0 w1 w2 w3 H D D2 D3 b C σ : ℝ} (hσ : σ * |X| = X) (σ1 : |σ| ≤ 1) (L0 : 0 ≤ L) (hL : |2 ^ 26 * y - X| ≤ L) (L26 : L ≤ 2 ^ 26) (en : n = X * X + 2 ^ 52) (hn : 2 ^ 22 * n' ≤ n ∧ n < 2 ^ 22 * n' + 2 ^ 22)
    (n0 : 2 ^ 30 ≤ n') (hm : 2 ^ 22 * m ≤ n - |X| * L) (m0 : 1 ≤ m) (k0 : 0 ≤ k) (hk : n' * k ≤ 2 ^ 60 ∧ 2 ^ 60 ≤ n' * (k + 1)) (h0 : L * L ≤ 2 ^ 22 * w0) (h1 : w0 * |X| ≤ 2 ^ 26 * w1) (h2 : w1 * (k + 1) ≤ 2 ^ 30 * w2)
    (h3 : w2 * 2 ^ 30 ≤ m * w3) (h4 : w3 ≤ 2 ^ 5 * H) (d1 : L * 2 ^ 30 ≤ m * D) (d2 : D * D ≤ 2 ^ 26 * D2) (d3 : D2 * D ≤ 2 ^ 26 * D3) (hb : D3 * 1431655766 ≤ 2 ^ 32 * b) (hC : |C - 2 ^ 26 * Real.arctan (X / 2 ^ 26)| ≤ 7 / 10) :
    |2 ^ 26 * Real.arctan y - (C - σ * H + (2 ^ 26 * y - X) * (k / 2 ^ 30))| ≤ H + b + 1 := by
  have mp : 0 < m := by linarith
  have np : 0 < n := by rw [en]; have := mul_self_nonneg X; positivity
  have n'p : 0 < n' := by linarith [show (0 : ℝ) < 2 ^ 30 by positivity]
  have ab : |X / 2 ^ 26| = |X| / 2 ^ 26 := by rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 26)]
  have eX : 1 + (X / 2 ^ 26) ^ 2 = n / 2 ^ 52 := by rw [en]; field_simp; ring
  obtain ⟨p, p0, p1, hp⟩ := at_rest (x := X / 2 ^ 26) (y := y) (u := (2 ^ 26 * y - X) / 2 ^ 26) (L := L / 2 ^ 26) (m := m / 2 ^ 30) (σ := σ) (by rw [ab, ← mul_div_assoc, hσ]) (by field_simp; ring)
    (by rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 26)]; exact div_le_div_of_nonneg_right hL (by positivity)) (by positivity)
    (by
      have a : -(|X| * L) ≤ X * (2 ^ 26 * y - X) := by
        have := (abs_le.1 (show |X * (2 ^ 26 * y - X)| ≤ |X| * L by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hL (abs_nonneg _))).1
        linarith
      have : 1 + X / 2 ^ 26 * y = (n + X * (2 ^ 26 * y - X)) / 2 ^ 52 := by rw [en]; field_simp; ring
      rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
      norm_num at hm a ⊢; linarith)
  rw [ab, eX] at p1
  rw [eX] at hp
  -- slope
  have s1 : 2 ^ 52 / n ≤ (k + 1) / 2 ^ 30 := by
    rw [div_le_div_iff₀ np (by positivity)]
    have a := mul_le_mul_of_nonneg_right hn.1 (by linarith : 0 ≤ k + 1)
    have b := hk.2; clear * - a b; norm_num at a b ⊢; linarith
  have s2 : (k - 1) / 2 ^ 30 ≤ 2 ^ 52 / n := by
    rw [div_le_div_iff₀ (by positivity) np]
    rcases le_total k 1 with q | q
    · have : (k - 1) * n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) np.le
      norm_num; linarith
    · have a := mul_le_mul_of_nonneg_left hn.2.le (by linarith : 0 ≤ k - 1)
      have k2 : k ≤ 2 ^ 30 := by
        have a := mul_le_mul_of_nonneg_right n0 k0
        have b := hk.1; clear * - a b; norm_num at a b ⊢; linarith
      have b := hk.1; clear * - a b k2 n0; norm_num at a b k2 n0 ⊢; linarith
  have sl : |(2 ^ 26 * y - X) * (2 ^ 52 / n - k / 2 ^ 30)| ≤ 2 ^ 26 * (1 / 2 ^ 30) := by
    rw [abs_mul]; refine mul_le_mul (hL.trans L26) ?_ (abs_nonneg _) (by positivity)
    rw [abs_le]; constructor <;> norm_num at s1 s2 ⊢ <;> linarith
  -- second order
  have w00 : 0 ≤ w0 := by have := mul_self_nonneg L; norm_num at h0; linarith
  have w10 : 0 ≤ w1 := by have := mul_nonneg w00 (abs_nonneg X); norm_num at h1; linarith
  have q1 : |X| / 2 ^ 26 * (L / 2 ^ 26) ^ 2 ≤ w1 / 2 ^ 30 := by
    rw [show |X| / 2 ^ 26 * (L / 2 ^ 26) ^ 2 = |X| * (L * L) / 2 ^ 78 by field_simp, div_le_div_iff₀ (by positivity) (by positivity)]
    have a := mul_le_mul_of_nonneg_left h0 (abs_nonneg X)
    clear * - a h1; norm_num at a h1 ⊢; linarith
  have q2 : |X| / 2 ^ 26 * (L / 2 ^ 26) ^ 2 / (n / 2 ^ 52) ≤ w2 / 2 ^ 30 := by
    rw [div_eq_mul_inv _ (n / 2 ^ 52), inv_div]
    refine (mul_le_mul q1 s1 (by positivity) (by positivity)).trans ?_
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    clear * - h2; norm_num at h2 ⊢; linarith
  have q3 : p ≤ w3 / 2 ^ 30 := by
    refine p1.trans ((div_le_div_of_nonneg_right q2 (by positivity)).trans ?_)
    rw [div_div_div_cancel_right₀ (by positivity), div_le_div_iff₀ mp (by positivity)]; linarith
  have q4 : 2 ^ 26 * p ≤ 2 * H := by clear * - q3 h4; norm_num at q3 h4 ⊢; linarith
  -- third order
  have DD : 0 ≤ D := by
    exact nonneg_of_mul_nonneg_right ((mul_nonneg L0 (by positivity)).trans d1) mp
  have r1 : L / 2 ^ 26 / (m / 2 ^ 30) ≤ D / 2 ^ 26 := by
    rw [div_div_div_eq, div_le_div_iff₀ (by positivity) (by positivity)]; clear * - d1; norm_num at d1 ⊢; linarith
  have r2 : (L / 2 ^ 26 / (m / 2 ^ 30)) ^ 3 / 3 ≤ b / 2 ^ 26 := by
    refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) r1 3) (by norm_num)).trans ?_
    have a := mul_le_mul_of_nonneg_right d2 DD
    have c : 0 ≤ D3 := by have := mul_nonneg (mul_nonneg DD DD) DD; clear * - a d3 this; norm_num at a d3; linarith
    rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    clear * - a c d3 hb; norm_num at a d3 hb ⊢; linarith
  have hp' : |2 ^ 26 * (Real.arctan y - (Real.arctan (X / 2 ^ 26) + (2 ^ 26 * y - X) / 2 ^ 26 / (n / 2 ^ 52) - σ * p))| ≤ b := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 26)]
    have := mul_le_mul_of_nonneg_left (hp.trans r2) (by positivity : (0 : ℝ) ≤ 2 ^ 26)
    rwa [mul_div_cancel₀ _ (by positivity : (2 : ℝ) ^ 26 ≠ 0)] at this
  have g : |σ * (H - 2 ^ 26 * p)| ≤ H := by
    have a : |(H - 2 ^ 26 * p)| ≤ H := by rw [abs_le]; constructor <;> linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ 26) p0]
    rw [abs_mul]
    exact (mul_le_mul σ1 a (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
  have T := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hp' sl)) ((abs_sub _ _).trans (add_le_add g hC)))
  refine le_trans (le_of_eq ?_) (T.trans ?_)
  · congr 1; field_simp; ring
  · norm_num; linarith

theorem c1 : (n1.z : ℝ) = 1 := by rw [show n1.z = 1 by decide]; norm_num
theorem c30 : (T30.z : ℝ) = 2 ^ 30 := by rw [show T30.z = 2 ^ 30 by decide]; norm_num
theorem c52 : (T52.z : ℝ) = 2 ^ 52 := by rw [show T52.z = 2 ^ 52 by decide]; norm_num
theorem mk1 {a b P : ℝ} (h : a < P * b + P) : a ≤ P * (b + 1) := by linarith
theorem nT_spec (X : I64 SS) : (2 ^ 22 * ((nT X).z : ℝ) ≤ X.z * X.z + 2 ^ 52 ∧ (X.z : ℝ) * X.z + 2 ^ 52 < 2 ^ 22 * (nT X).z + 2 ^ 22) ∧ 1073741824 ≤ (nT X).z := by
  unfold nT
  have f := fl 22 ((X.mul X).add T52) (by decide)
  rw [z_wk]
  constructor
  · rwa [z_add, z_mul, Int.cast_add, Int.cast_mul, c52] at f
  · have h : (4503599627370496 : ℤ) ≤ ((X.mul X).add T52).z := by rw [z_add, z_mul, show T52.z = 4503599627370496 by decide]; linarith [mul_self_nonneg X.z]
    rw [z_shr]
    generalize ((X.mul X).add T52).z = W at h ⊢
    omega
theorem mT_spec (X L : I64 SS) : 2 ^ 22 * ((mT X L).z : ℝ) ≤ X.z * X.z + 2 ^ 52 - |(X.z : ℝ)| * L.z := by
  unfold mT
  have f := (fl 22 (((X.mul X).add T52).sub ((ab X).mul L)) (by decide)).1
  rw [z_wk]
  rwa [z_sub, z_add, z_mul, z_mul, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_mul, c52, abz] at f
theorem kT_spec (n : I64 2147483649) (h) (hn : 1073741824 ≤ n.z) : 0 ≤ (kT n h).z ∧ (n.z : ℝ) * (kT n h).z ≤ 2 ^ 60 ∧ (2 : ℝ) ^ 60 ≤ n.z * ((kT n h).z + 1) := by
  have e60 : T60.z = 1152921504606846976 := by decide
  have k30 : (dv T60 n h).z.natAbs ≤ 1073741824 := by
    rw [z_dv, e60, Int.natAbs_tdiv]
    calc _ ≤ (1152921504606846976 : ℤ).natAbs / 1073741824 := Nat.div_le_div_left (by omega) (by norm_num)
      _ = _ := by norm_num
  have ek : (kT n h).z = (dv T60 n h).z := z_cutR k30
  have a := dv_up T60 n h
  have b := dv_lo T60 n h (by rw [e60]; norm_num)
  rw [ek]
  rw [e60] at a b
  norm_num at a b ⊢
  exact ⟨b.2, b.1, a⟩
theorem h2T_spec (X L : I64 SS) (k : I64 1073741824) (m : I64 4294967296) (h) : ∃ w0 w1 w2 w3 : ℝ, (L.z : ℝ) * L.z ≤ 2 ^ 22 * w0 ∧ w0 * |(X.z : ℝ)| ≤ 2 ^ 26 * w1 ∧ w1 * (k.z + 1) ≤ 2 ^ 30 * w2 ∧
    w2 * 2 ^ 30 ≤ m.z * w3 ∧ w3 ≤ 2 ^ 5 * (h2T X L k m h).z := by
  unfold h2T; simp only []
  have g0 := mk1 (fl 22 (L.mul L) (by decide)).2
  generalize shr 22 (L.mul L) = W0 at *
  have g1 := mk1 (fl 26 ((W0.add n1).mul (ab X)) (by decide)).2
  generalize shr 26 ((W0.add n1).mul (ab X)) = W1 at *
  have g2 := mk1 (fl 30 ((W1.add n1).mul (k.add n1)) (by decide)).2
  generalize shr 30 ((W1.add n1).mul (k.add n1)) = W2 at *
  have g3 := dv_up ((W2.add n1).mul T30) m h
  generalize dv ((W2.add n1).mul T30) m h = W3 at *
  have g4 := mk1 (fl 5 (W3.add n1) (by decide)).2
  generalize shr 5 (W3.add n1) = G at *
  simp only [z_wk, z_add, z_mul, Int.cast_add, Int.cast_mul, abz, c1, c30] at *
  exact ⟨_, _, _, _, g0, g1, g2, g3, g4⟩
theorem dT0_spec (L : I64 SS) (m : I64 4294967296) (h) (hL : 0 ≤ L.z) : (L.z : ℝ) * 2 ^ 30 ≤ m.z * (dT0 L m h).z ∧ 0 ≤ (dT0 L m h).z := by
  unfold dT0
  have a := dv_up (L.mul T30) m h
  have b := (dv_lo (L.mul T30) m h (by rw [z_mul, show T30.z = 1073741824 by decide]; exact mul_nonneg hL (by norm_num))).2
  generalize dv (L.mul T30) m h = V at *
  rw [z_wk]
  constructor
  · rw [z_mul, Int.cast_mul, c30] at a
    rw [z_add, Int.cast_add, c1]; exact a
  · rw [z_add, show n1.z = 1 by decide]; omega
theorem b3T_spec (D : I64 134217728) : ∃ D2 D3 : ℝ, (D.z : ℝ) * D.z ≤ 2 ^ 26 * D2 ∧ D2 * D.z ≤ 2 ^ 26 * D3 ∧ D3 * 1431655766 ≤ 2 ^ 32 * (b3T D).z := by
  unfold b3T; simp only []
  have g0 := mk1 (fl 26 (D.mul D) (by decide)).2
  generalize shr 26 (D.mul D) = W0 at *
  have g1 := mk1 (fl 26 ((W0.add n1).mul D) (by decide)).2
  generalize shr 26 ((W0.add n1).mul D) = W1 at *
  have g2 := mk1 (fl 32 ((W1.add n1).mul (⟨1431655766, by decide⟩ : I64 1431655766)) (by decide)).2
  have cK : ((⟨1431655766, by decide⟩ : I64 1431655766).z : ℝ) = 1431655766 := by rw [show (⟨1431655766, by decide⟩ : I64 1431655766).z = 1431655766 by decide]; norm_num
  rw [z_mul _ (⟨1431655766, by decide⟩ : I64 1431655766), Int.cast_mul, cK] at g2
  generalize shr 32 ((W1.add n1).mul (⟨1431655766, by decide⟩ : I64 1431655766)) = B at *
  simp only [z_wk, z_add, z_mul, Int.cast_add, Int.cast_mul, c1] at *
  exact ⟨_, _, g0, g1, g2⟩

theorem mem_atanAt (ht : Cube t) {Y : TM} {y : ℝ} (hY : Mem Y t y) (X L : I64 SS) (hX : X.z = Y.c.z) (hL : L.z = Y.L.z) : Mem (atanAt Y X L) t (Real.arctan y) := by
  unfold atanAt; simp only []
  split
  swap
  · exact mem_bad _
  rename_i hm
  refine stp_mem ht hY _ _ _ _ fun ho hk => ?_
  rw [Bool.and_eq_true, le_iff] at hk
  obtain ⟨f1, f2⟩ := hk
  have dv0 := hY.dev ht ho
  have zL : (0 : ℝ) ≤ (L.z : ℝ) := by rw [hL, z_L]; positivity
  have zL' : 0 ≤ L.z := by exact_mod_cast zL
  have LS : (L.z : ℝ) ≤ 2 ^ 26 := (le_abs_self _).trans ((absR L).trans (by norm_num))
  rw [← hX, ← hL] at dv0
  rw [← hX]
  obtain ⟨fn, n0⟩ := nT_spec X
  have fm := mT_spec X L
  have m1 := toR hm.2
  have vk := kT_spec (nT X) hm.1 n0
  have hC := atC_near X
  generalize kT (nT X) hm.1 = k at *
  have d0 := dT0_spec L (mT X L) hm.2 zL'
  rw [show (⟨134217728, by decide⟩ : I64 134217728).z = 134217728 by decide] at f2
  have eD : (I64.cut 134217728 (dT0 L (mT X L) hm.2).v (-134217728) 134217728).z = (dT0 L (mT X L) hm.2).z := z_cutR (by show (dT0 L (mT X L) hm.2).z.natAbs ≤ _; omega)
  rw [← eD] at d0
  generalize I64.cut 134217728 (dT0 L (mT X L) hm.2).v (-134217728) 134217728 = D at *
  obtain ⟨D2, D3, c2, c3, c4⟩ := b3T_spec D
  generalize b3T D = B at *
  obtain ⟨w0, w1, w2, w3, g0, g1, g2, g3, g4⟩ := h2T_spec X L k (mT X L) hm.2
  have eH := z_ft f1
  rw [← eH] at g4
  generalize cutB (h2T X L k (mT X L) hm.2).v = H at *
  have R := fun σ hσ σ1 => atan_real (C := (atC X).z) (σ := σ) hσ σ1 zL dv0 LS rfl fn (by exact (by norm_num : (2 : ℝ) ^ 30 ≤ 1073741824).trans (by exact_mod_cast n0)) (m := (mT X L).z) fm m1
    (by exact_mod_cast vk.1) vk.2 g0 g1 g2 g3 g4 d0.1 c2 c3 c4 hC
  rw [z_wk (add _ n1), z_wk k, z_add _ n1, z_add H, Int.cast_add, Int.cast_add, c1]
  by_cases h : X.v < 0
  · have h'' : (X.z : ℝ) < 0 := by exact_mod_cast (show X.z < 0 from Int64.lt_iff_toInt_lt.1 h)
    have G := R (-1) (by rw [abs_of_neg h'']; ring) (by norm_num)
    rw [if_pos h, z_wk (add _ _), z_add, Int.cast_add, show ((atC X).z : ℝ) + H.z = (atC X).z - -1 * H.z by ring]
    exact G
  · have h'' : (0 : ℝ) ≤ X.z := by exact_mod_cast (show 0 ≤ X.z from not_lt.1 (fun q => h (Int64.lt_iff_toInt_lt.2 q)))
    have G := R 1 (by rw [abs_of_nonneg h'']; ring) (by norm_num)
    rw [if_neg h, z_wk (sub _ _), z_sub, Int.cast_sub]
    rw [one_mul] at G
    exact G
theorem mem_atanTM (ht : Cube t) {Y : TM} {y : ℝ} (hY : Mem Y t y) : Mem (atanTM Y) t (Real.arctan y) := by
  unfold atanTM
  split
  swap
  · exact mem_bad _
  rename_i hr
  have r1 := (leI (k := -67108864) (by decide)).1.1 hr.1
  have r2 := (leI (k := 67108864) (by decide)).2.1 hr.2
  have r3 : 0 ≤ Y.L.z := by have : (0 : ℝ) ≤ (Y.L.z : ℝ) := by { rw [z_L]; positivity }
                            exact_mod_cast this
  unfold TM.lo at r1; unfold TM.hi at r2; rw [z_sub] at r1; rw [z_add] at r2
  exact mem_atanAt ht hY _ _ (z_cutR (by show Y.c.z.natAbs ≤ 67108864; omega)) (z_cutR (by show Y.L.z.natAbs ≤ 67108864; omega))
end U
export U (mem_sqrtTM mem_atanTM mem_s3TM)
end SigmaFifteen.FarR.Pair
