import Solutions.Sigma15R.PpSf
import Solutions.Sigma14R.RF
/-! # Polynomial side: Taylor's formula for one wave -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.FarR.Pair.Pp
open Finset
open SigmaFourteen.Rotlat (cosT sinT cos_taylor sin_taylor)

/-- the truncated exponential -/
def eT (z : ℂ) : ℂ := ∑ n ∈ range 8, z ^ n / n.factorial
theorem eT_near {s : ℝ} (hs : |s| ≤ 5 / 2) : ‖Complex.exp (s * Complex.I) - eT (Complex.I * s)‖ ≤ 103 / 100 * (|s| ^ 8 / 40320) := by
  have a := cos_taylor 6 s; have b := sin_taylor 4 s
  have e : Complex.exp (s * Complex.I) - eT (Complex.I * s) = ⟨Real.cos s - cosT 4 s, Real.sin s - sinT 4 s⟩ := by
    have e2 : eT (Complex.I * s) = (cosT 4 s : ℂ) + (sinT 4 s : ℂ) * Complex.I := by
      unfold eT cosT sinT; simp only [sum_range_succ, sum_range_zero, Nat.factorial]; push_cast
      have h2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have h3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, h2]; ring
      have h4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
      have h5 : Complex.I ^ 5 = Complex.I := by rw [pow_succ, h4]; ring
      have h6 : Complex.I ^ 6 = -1 := by rw [show 6 = 4 + 2 from rfl, pow_add, h4, h2]; ring
      have h7 : Complex.I ^ 7 = -Complex.I := by rw [show 7 = 4 + 3 from rfl, pow_add, h4, h3]; ring
      simp only [mul_pow, h2, h3, h4, h5, h6, h7]; ring
    rw [e2, expI]; apply Complex.ext <;> simp
  have f1 : ((2 * 4).factorial : ℝ) = 40320 := by norm_num [Nat.factorial]
  have f2 : ((2 * 4 + 1).factorial : ℝ) = 362880 := by norm_num [Nat.factorial]
  have f3 : ((2 * 6).factorial : ℝ) = 479001600 := by norm_num [Nat.factorial]
  rw [f3] at a; rw [f2] at b
  set M := |s| ^ 8 / 40320 with hM
  have M0 : 0 ≤ M := by positivity
  have b : |Real.sin s - sinT 4 s| ≤ |s| / 9 * M := by
    refine b.trans ?_
    rw [show 2 * 4 + 1 = 8 + 1 from rfl, pow_succ, hM]
    linarith
  have s0 := abs_nonneg s
  have x1 : |s| ^ 2 ≤ 25 / 4 := (pow_le_pow_left₀ s0 hs 2).trans (by norm_num)
  have x0 : 0 ≤ |s| ^ 2 := by positivity
  have a : |Real.cos s - cosT 4 s| ≤ (1 - |s| ^ 2 / 100) * M := by
    have e6 : cosT 6 s = cosT 4 s + M * (1 - |s| ^ 2 / 90) := by
      unfold cosT; rw [sum_range_succ, sum_range_succ, hM, pow_abs, show 8 = 2 * 4 from rfl, pow_mul, abs_of_nonneg (pow_nonneg (sq_nonneg s) 4), sq_abs]; norm_num [Nat.factorial]; ring
    have e12 : |s| ^ (2 * 6) / 479001600 = M * ((|s| ^ 2) ^ 2 / 11880) := by rw [hM]; ring
    rw [e6, e12] at a
    have q1 : (|s| ^ 2) ^ 2 ≤ 25 / 4 * |s| ^ 2 := by rw [pow_two (|s| ^ 2)]; exact mul_le_mul_of_nonneg_right x1 x0
    have m1 := mul_le_mul_of_nonneg_left q1 M0
    have m2 := mul_le_mul_of_nonneg_left x1 M0
    have m3 := mul_nonneg M0 x0
    have a := abs_le.1 a
    rw [abs_le]; constructor <;> linarith [a.1, a.2]
  rw [e, ← abs_of_nonneg (norm_nonneg _), ← abs_of_nonneg (by positivity : 0 ≤ 103 / 100 * M), ← sq_le_sq, Complex.sq_norm, Complex.normSq_apply]
  dsimp only
  have a := sq_le_sq' (abs_le.1 a).1 (abs_le.1 a).2; have b := sq_le_sq' (abs_le.1 b).1 (abs_le.1 b).2
  have x2 : (|s| ^ 2) ^ 2 ≤ 25 / 4 * |s| ^ 2 := by rw [pow_two (|s| ^ 2)]; exact mul_le_mul_of_nonneg_right x1 x0
  have k : (1 - |s| ^ 2 / 100) ^ 2 + (|s| / 9) ^ 2 ≤ (103 / 100) ^ 2 := by
    rw [show (1 - |s| ^ 2 / 100) ^ 2 + (|s| / 9) ^ 2 = 1 - |s| ^ 2 / 50 + (|s| ^ 2) ^ 2 / 10000 + |s| ^ 2 / 81 by ring]; linarith
  have := mul_le_mul_of_nonneg_right k (sq_nonneg M)
  rw [← pow_two, ← pow_two]
  exact (add_le_add a b).trans (le_trans (le_of_eq (by ring)) (this.trans (le_of_eq (by ring))))

/-- sum over `i + j + k ≤ 7` -/
def T3 {R : Type} [AddCommMonoid R] (f : ℕ → ℕ → ℕ → R) : R := ∑ k ∈ range 8, ∑ j ∈ range (8 - k), ∑ i ∈ range (8 - k - j), f k j i
theorem multinom (A B C : ℂ) : T3 (fun k j i => C ^ k / k.factorial * (B ^ j / j.factorial) * (A ^ i / i.factorial)) = eT (A + B + C) := by
  unfold T3 eT
  simp only [sum_range_succ, sum_range_zero, Nat.factorial, Nat.sub_zero, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, zero_add]
  ring
theorem T3_add {f g : ℕ → ℕ → ℕ → ℝ} : T3 (fun k j i => f k j i + g k j i) = T3 f + T3 g := by unfold T3; simp only [sum_add_distrib]
theorem T3_mul {R : Type} [NonUnitalNonAssocSemiring R] (c : R) (f : ℕ → ℕ → ℕ → R) : T3 (fun k j i => c * f k j i) = c * T3 f := by unfold T3; simp only [mul_sum]
theorem T3_le {f g : ℕ → ℕ → ℕ → ℝ} (h : ∀ k j i, i + j + k ≤ 7 → |f k j i| ≤ g k j i) : |T3 f| ≤ T3 g := by
  unfold T3
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => h k j i ?_)))
  simp only [mem_range] at hk hj hi; omega
theorem T3_list {α R : Type} [AddCommMonoid R] (l : List α) (f : α → ℕ → ℕ → ℕ → R) : T3 (fun k j i => (l.map fun a => f a k j i).sum) = (l.map fun a => T3 (f a)).sum := by
  induction l with
  | nil => simp [T3]
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; rw [← ih]; unfold T3; simp only [sum_add_distrib]
theorem T3_sum {R : Type} [AddCommMonoid R] (n : ℕ) (f : ℕ → ℕ → ℕ → ℕ → R) : T3 (fun k j i => ∑ m ∈ range n, f m k j i) = ∑ m ∈ range n, T3 (f m) := by
  induction n with
  | zero => simp [T3]
  | succ n ih => simp only [sum_range_succ]; rw [← ih]; unfold T3; simp only [sum_add_distrib]

/-- **one wave** -/
theorem wave_taylor {θ1 θ2 θ3 φ1 φ2 φ3 u v w s : ℝ} (hs : |θ1 * u + θ2 * v + θ3 * w| ≤ s) (h2 : s ≤ 5 / 2) :
    ‖Complex.exp (((φ1 + φ2 + φ3 + (θ1 * u + θ2 * v + θ3 * w) : ℝ) : ℂ) * Complex.I) - T3 (fun k j i => ((u ^ i * v ^ j * w ^ k : ℝ) : ℂ) * (tau θ3 φ3 k * tau θ2 φ2 j * tau θ1 φ1 i))‖ ≤ 103 / 100 * (s ^ 8 / 40320) := by
  set E := Complex.exp (((φ1 + φ2 + φ3 : ℝ) : ℂ) * Complex.I) with hE
  have e1 : Complex.exp (((φ1 + φ2 + φ3 + (θ1 * u + θ2 * v + θ3 * w) : ℝ) : ℂ) * Complex.I) = E * Complex.exp (((θ1 * u + θ2 * v + θ3 * w : ℝ) : ℂ) * Complex.I) := by
    rw [hE, ← Complex.exp_add]; congr 1; push_cast; ring
  have e3 : E = Complex.exp ((φ1 : ℂ) * Complex.I) * Complex.exp ((φ2 : ℂ) * Complex.I) * Complex.exp ((φ3 : ℂ) * Complex.I) := by
    rw [hE, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : T3 (fun k j i => ((u ^ i * v ^ j * w ^ k : ℝ) : ℂ) * (tau θ3 φ3 k * tau θ2 φ2 j * tau θ1 φ1 i)) = E * eT (Complex.I * ((θ1 * u + θ2 * v + θ3 * w : ℝ) : ℂ)) := by
    rw [show Complex.I * ((θ1 * u + θ2 * v + θ3 * w : ℝ) : ℂ) = Complex.I * θ1 * u + Complex.I * θ2 * v + Complex.I * θ3 * w by push_cast; ring, ← multinom, ← T3_mul]
    congr 1; funext k j i; unfold tau; rw [e3]; push_cast; simp only [mul_pow]; ring
  rw [e1, e2, ← mul_sub, norm_mul, hE, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine (eT_near (hs.trans h2)).trans ?_
  have := pow_le_pow_left₀ (abs_nonneg _) hs 8
  linarith
end SigmaFifteen.FarR.Pair.Pp
