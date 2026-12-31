import Solutions.Sigma15.FiS
import Solutions.Sigma15.FiTab
import Solutions.Sigma15.NumBin2
/-!
# Areas of thin pieces

The area above a level between two directions `u0 < u1` below the edge is `(tan u1 - tan u0 - L (u1 - u0)) / 2`. For thin pieces the tangents from the table are too coarse, so
`tan u1 - tan u0 = sin (u1 - u0) / (cos u0 cos u1)`: the width is a factor, and the relative error is that of the height.
-/
set_option autoImplicit false
set_option exponentiation.threshold 5000
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
namespace SigmaFifteen.NumF
open SigmaFifteen.Num
noncomputable section
theorem ar_lo {u s S A d l K x : ℝ} (u0 : 0 ≤ u) (s0 : 0 ≤ s) (hS : S ≤ s) (d0 : 0 < d) (K0 : 0 < K) (k : 0 ≤ A * d - l * K) (h : A / K ≤ x) : u * S * (A * d - l * K) / (d * K) ≤ u * s * (x - l / d) := by
  calc u * S * (A * d - l * K) / (d * K) ≤ u * s * (A * d - l * K) / (d * K) := by gcongr
    _ = u * s * (A / K - l / d) := by field_simp
    _ ≤ _ := by gcongr
theorem ar_hi {u s S A d l K x N : ℝ} (u0 : 0 ≤ u) (s0 : 0 ≤ s) (hS : s ≤ S) (d0 : 0 < d) (K0 : 0 < K) (N0 : 0 ≤ N) (k : A * d - l * K ≤ N) (h : x ≤ A / K) : u * s * (x - l / d) ≤ u * S * N / (d * K) := by
  calc u * s * (x - l / d) ≤ u * s * (A / K - l / d) := by gcongr
    _ = u * s * (A * d - l * K) / (d * K) := by field_simp
    _ ≤ u * s * N / (d * K) := by gcongr
    _ ≤ _ := by gcongr
theorem ar_ok {e0 e1 uh l ld : ℕ} {u0 u1 : ℝ} (hd : 0 < ld) (hu : u1 - u0 = 2 * (2 * Real.pi * uh / NA)) (h0 : 0 ≤ u0) (h1 : u1 ≤ Real.pi / 6)
    (hc0 : |((e0 % 1073741824 : ℕ) : ℝ) - 2 ^ 28 - 2 ^ 28 * Real.cos u0| ≤ 1) (hc1 : |((e1 % 1073741824 : ℕ) : ℝ) - 2 ^ 28 - 2 ^ 28 * Real.cos u1| ≤ 1) :
    (0 < arD e0 e1 uh l ld → (arD e0 e1 uh l ld : ℝ) ≤ 2 ^ 39 * (Real.tan u1 - Real.tan u0 - l / ld * (u1 - u0))) ∧
      2 ^ 39 * (Real.tan u1 - Real.tan u0 - l / ld * (u1 - u0)) ≤ arU e0 e1 uh l ld := by
  have d0 : (0 : ℝ) < ld := by exact_mod_cast hd
  have hp := Real.pi_pos
  have p4 := Real.pi_lt_four
  have n0 : (0 : ℝ) < NA := by norm_num [NA]
  obtain ⟨s, hs⟩ : ∃ s, s = 2 ^ 40 * (2 * Real.pi / NA) := ⟨_, rfl⟩
  have st := abs_le.1 step_near
  rw [← hs] at st
  have S1 : (1 : ℕ) ≤ STEP := by norm_num [STEP]
  obtain ⟨S, hS⟩ : ∃ S, S = STEP := ⟨_, rfl⟩
  rw [← hS] at st S1
  have S1' : (1 : ℝ) ≤ S := by exact_mod_cast S1
  have s0 : 0 ≤ s := by rw [hs]; positivity
  have r0 : (0 : ℝ) ≤ uh := Nat.cast_nonneg _
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = u1 - u0 := ⟨_, rfl⟩
  have eδ : δ = uh * s / 2 ^ 39 := by rw [hδ, hu, hs]; ring
  have δ0 : 0 ≤ δ := by rw [eδ]; positivity
  have δ1 : δ ≤ 1 := by linarith
  have u01 : u0 ≤ u1 := by linarith
  -- cosines
  have hC : ∀ u : ℝ, 0 ≤ u → u ≤ Real.pi / 6 → 4 / 5 ≤ Real.cos u := fun u a b => by
    have := cos_ge a b
    have h3 : (8 / 5 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  have c0 := hC u0 h0 (by linarith); have c1 := hC u1 (by linarith) h1
  have rd : ∀ (e : ℕ) (C : ℝ), 4 / 5 ≤ C → |((e % 1073741824 : ℕ) : ℝ) - 2 ^ 28 - 2 ^ 28 * C| ≤ 1 →
      ((e % 1073741824 - 268435457 : ℕ) : ℝ) ≤ 2 ^ 28 * C ∧ 2 ^ 28 * C ≤ ((e % 1073741824 - 268435455 : ℕ) : ℝ) ∧ (0 : ℝ) < ((e % 1073741824 - 268435457 : ℕ) : ℝ) := fun e C hC h => by
    have h := abs_le.1 h
    generalize e % 1073741824 = E at h ⊢
    have g : (268435458 : ℝ) ≤ E := by linarith
    have g : 268435458 ≤ E := by exact_mod_cast g
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    exact ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨x0, y0, p0⟩ := rd e0 _ c0 hc0
  obtain ⟨x1, y1, p1⟩ := rd e1 _ c1 hc1
  -- the sine
  obtain ⟨Xl, hXl⟩ : ∃ n, n = 2 * uh * uh * (S - 1) * (S - 1) / 3145728 := ⟨_, rfl⟩
  obtain ⟨Xh, hXh⟩ : ∃ n, n = 2 * uh * uh * (S + 1) * (S + 1) / 3145728 + 1 := ⟨_, rfl⟩
  obtain ⟨Er, hEr⟩ : ∃ n, n = Xh * uh * (S + 1) / 1099511627776 + 1 := ⟨_, rfl⟩
  have up : ∀ a b : ℕ, 0 < b → (a : ℝ) / b ≤ ((a / b + 1 : ℕ) : ℝ) := fun a b _ => by push_cast; exact bin_div_up a b
  have bl : (Xl : ℝ) ≤ 2 ^ 60 * (δ ^ 2 / 6) := by
    have : (Xl : ℝ) ≤ ((2 * uh * uh * (S - 1) * (S - 1) : ℕ) : ℝ) / (3145728 : ℕ) := by rw [hXl]; exact Nat.cast_div_le
    refine this.trans ?_
    rw [eδ]; push_cast [Nat.cast_sub S1]
    have a : (S - 1 : ℝ) * (S - 1) ≤ s * s := mul_le_mul (by linarith) (by linarith) (by linarith) s0
    have := mul_le_mul_of_nonneg_left a (mul_nonneg (mul_nonneg zero_le_two r0) r0)
    rw [div_le_iff₀ (by norm_num)]
    linarith
  have bh : 2 ^ 60 * (δ ^ 2 / 6) ≤ Xh := by
    refine le_trans ?_ (hXh ▸ up _ 3145728 (by norm_num))
    rw [eδ]; push_cast
    have a : s * s ≤ (S + 1 : ℝ) * (S + 1) := mul_le_mul (by linarith) (by linarith) s0 (by linarith)
    have := mul_le_mul_of_nonneg_left a (mul_nonneg (mul_nonneg zero_le_two r0) r0)
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have be : 2 ^ 60 * (δ ^ 3 / 12) ≤ Er := by
    refine le_trans ?_ (hEr ▸ up _ 1099511627776 (by norm_num))
    push_cast
    rw [le_div_iff₀ (by norm_num)]
    have a : (uh : ℝ) * s ≤ uh * (S + 1) := mul_le_mul_of_nonneg_left (by linarith) r0
    have b := mul_le_mul bh a (mul_nonneg r0 s0) (Nat.cast_nonneg _)
    have : 2 ^ 60 * (δ ^ 3 / 12) * 1099511627776 = 2 ^ 60 * (δ ^ 2 / 6) * (uh * s) := by
      rw [show (uh : ℝ) * s = 2 ^ 39 * δ by rw [eδ]; ring]; ring
    rw [this]; linarith
  obtain ⟨σ, e1', σ1, σ2⟩ : ∃ σ, Real.sin δ = σ * δ ∧ 1 - δ ^ 2 / 6 - δ ^ 3 / 12 ≤ σ ∧ σ ≤ 1 - δ ^ 2 / 6 + δ ^ 3 / 12 := by
    rcases eq_or_lt_of_le δ0 with e | e
    · exact ⟨1, by rw [← e]; simp, by rw [← e]; norm_num, by rw [← e]; norm_num⟩
    · refine ⟨Real.sin δ / δ, by field_simp, ?_, ?_⟩
      all_goals
        have b := abs_le.1 (Real.sin_bound (x := δ) (by rwa [abs_of_nonneg δ0]))
        rw [abs_of_nonneg δ0] at b
        have k0 : 0 ≤ δ ^ 4 := by positivity
        have k : δ ^ 4 * (5 / 96) ≤ δ ^ 4 / 12 := by linarith
      · rw [le_div_iff₀ e]; nlinarith [b.1]
      · rw [div_le_iff₀ e]; nlinarith [b.2]
  -- the formula
  have C0 : 0 < Real.cos u0 := by linarith
  have C1 : 0 < Real.cos u1 := by linarith
  have eT : 2 ^ 39 * (Real.tan u1 - Real.tan u0 - l / ld * (u1 - u0)) = uh * s * (σ / (Real.cos u0 * Real.cos u1) - l / ld) := by
    have t : Real.tan u1 - Real.tan u0 = σ * δ / (Real.cos u0 * Real.cos u1) := by
      rw [← e1', hδ, Real.sin_sub, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]; field_simp
    rw [t, ← hδ, show (uh : ℝ) * s = 2 ^ 39 * δ by rw [eδ]; ring]; ring
  rw [eT]
  obtain ⟨CC, hCC⟩ : ∃ c, c = Real.cos u0 * Real.cos u1 := ⟨_, rfl⟩
  have CC0 : 0 < CC := by rw [hCC]; positivity
  rw [← hCC]
  have hx : ((e0 % 1073741824 - 268435457 : ℕ) : ℝ) * ((e1 % 1073741824 - 268435457 : ℕ) : ℝ) ≤ 2 ^ 56 * CC := by
    rw [hCC, show (2 : ℝ) ^ 56 * (Real.cos u0 * Real.cos u1) = (2 ^ 28 * Real.cos u0) * (2 ^ 28 * Real.cos u1) by ring]
    exact mul_le_mul x0 x1 p1.le (by positivity)
  have hy : 2 ^ 56 * CC ≤ ((e0 % 1073741824 - 268435455 : ℕ) : ℝ) * ((e1 % 1073741824 - 268435455 : ℕ) : ℝ) := by
    rw [hCC, show (2 : ℝ) ^ 56 * (Real.cos u0 * Real.cos u1) = (2 ^ 28 * Real.cos u0) * (2 ^ 28 * Real.cos u1) by ring]
    exact mul_le_mul y0 y1 (by positivity) ((by positivity : (0 : ℝ) ≤ 2 ^ 28 * Real.cos u0).trans y0)
  have px : 0 < ((e0 % 1073741824 - 268435457 : ℕ) : ℝ) * ((e1 % 1073741824 - 268435457 : ℕ) : ℝ) := mul_pos p0 p1
  have us : 0 ≤ (uh : ℝ) * s := mul_nonneg r0 s0
  constructor
  · unfold arD
    rw [← hS]
    simp only [add', mul', sub', div', mod', ← hXh, ← hEr]
    obtain ⟨A, hA⟩ : ∃ n, n = (1152921504606846976 - (Xh + Er)) * 72057594037927936 / ((e0 % 1073741824 - 268435455) * (e1 % 1073741824 - 268435455)) := ⟨_, rfl⟩
    rw [← hA]
    intro hpos
    have g : l * 1152921504606846976 ≤ A * ld := by
      by_contra hn
      rw [Nat.sub_eq_zero_of_le (not_le.1 hn).le, mul_zero, Nat.zero_div] at hpos
      exact absurd hpos (lt_irrefl _)
    have A0 : A ≠ 0 := by
      intro z
      rw [z, zero_mul, Nat.zero_sub, mul_zero, Nat.zero_div] at hpos
      exact absurd hpos (lt_irrefl _)
    have hX : Xh + Er ≤ 1152921504606846976 := by
      by_contra hn
      rw [Nat.sub_eq_zero_of_le (not_le.1 hn).le, zero_mul, Nat.zero_div] at hA
      exact A0 hA
    have aA : (A : ℝ) / 2 ^ 60 ≤ σ / CC := by
      have : (A : ℝ) ≤ ((1152921504606846976 - (Xh + Er)) * 72057594037927936 : ℕ) / (((e0 % 1073741824 - 268435455) * (e1 % 1073741824 - 268435455) : ℕ) : ℝ) := by rw [hA]; exact Nat.cast_div_le
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hX] at this
      push_cast at this
      have n : (0 : ℝ) ≤ (1152921504606846976 - (Xh + Er)) * 72057594037927936 := by
        have : ((Xh + Er : ℕ) : ℝ) ≤ (1152921504606846976 : ℕ) := Nat.cast_le.2 hX
        push_cast at this; nlinarith
      have t := this.trans (div_le_div_of_nonneg_left n (by positivity) hy)
      rw [div_le_div_iff₀ (by positivity) CC0]
      rw [le_div_iff₀ (by positivity)] at t
      nlinarith
    refine (Nat.cast_div_le (α := ℝ)).trans ?_
    push_cast [Nat.cast_sub g, Nat.cast_sub S1]
    have k1 : (0 : ℝ) ≤ A * ld - l * 1152921504606846976 := by
      have : ((l * 1152921504606846976 : ℕ) : ℝ) ≤ ((A * ld : ℕ) : ℝ) := Nat.cast_le.2 g
      push_cast at this; linarith
    exact ar_lo r0 s0 (by linarith) d0 (by norm_num) k1 (aA.trans' (le_of_eq (by norm_num)))
  · unfold arU
    rw [← hS]
    simp only [add', mul', sub', div', mod', ← hXl, ← hXh, ← hEr]
    obtain ⟨A, hA⟩ : ∃ n, n = (1152921504606846976 - Xl + Er) * 72057594037927936 / ((e0 % 1073741824 - 268435457) * (e1 % 1073741824 - 268435457)) + 1 := ⟨_, rfl⟩
    rw [← hA]
    have aA : σ / CC ≤ A / 2 ^ 60 := by
      have q0 : 0 < (e0 % 1073741824 - 268435457) * (e1 % 1073741824 - 268435457) := by exact_mod_cast px
      have := up ((1152921504606846976 - Xl + Er) * 72057594037927936) _ q0
      rw [← hA, div_le_iff₀ (by exact_mod_cast q0)] at this
      have sb := sub_ge 1152921504606846976 Xl
      push_cast at this sb
      have t := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) A)
      rw [div_le_div_iff₀ CC0 (by norm_num)]
      have m : (1152921504606846976 - (Xl : ℝ) + Er) * 72057594037927936 ≤ A * (2 ^ 56 * CC) := by
        refine le_trans ?_ (this.trans t)
        refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
        linarith
      have m2 : 2 ^ 60 * σ ≤ 1152921504606846976 - (Xl : ℝ) + Er := by linarith
      linarith
    refine le_trans ?_ (up _ _ (Nat.mul_pos hd (by norm_num)))
    have sb := sub_ge (A * ld) (l * 1152921504606846976)
    have N0 : (0 : ℝ) ≤ ((A * ld - l * 1152921504606846976 : ℕ) : ℝ) := Nat.cast_nonneg _
    generalize A * ld - l * 1152921504606846976 = N at sb N0 ⊢
    push_cast at sb ⊢
    exact ar_hi (A := A) r0 s0 (by linarith) d0 (by norm_num) N0 (by linarith) (aA.trans (le_of_eq (by norm_num)))
end
end SigmaFifteen.NumF
#print axioms SigmaFifteen.NumF.ar_ok
