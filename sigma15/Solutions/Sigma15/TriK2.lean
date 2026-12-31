import Solutions.Sigma15.TriK1
import Solutions.Sigma15.Defs
import Mathlib.Analysis.Convex.Deriv
/-! # Triangles, tables: piecewise linear functions, the certificate and its kernels -/
set_option autoImplicit false
namespace SigmaFifteen.Tri.K
open Finset SigmaFourteen Real

/-! ## Piecewise linear functions -/
/-- `0` up to `a`, `1` from `b` on -/
noncomputable def rmp (a b x : ℝ) : ℝ := if x ≤ a then 0 else if b ≤ x then 1 else (x - a) / (b - a)
/-- values `v 0`, .., `v n` at `z 0 < .. < z n`, linear between them, constant outside -/
noncomputable def pl (n : ℕ) (z v : ℕ → ℝ) (x : ℝ) : ℝ := v 0 + ∑ g ∈ range n, (v (g + 1) - v g) * rmp (z g) (z (g + 1)) x

theorem pl_succ (n : ℕ) (z v : ℕ → ℝ) (x : ℝ) : pl (n + 1) z v x = pl n z v x + (v (n + 1) - v n) * rmp (z n) (z (n + 1)) x := by
  unfold pl; rw [sum_range_succ]; ring
theorem pl_right {z v : ℕ → ℝ} {x : ℝ} : ∀ {n : ℕ}, (∀ g < n, z g < z (g + 1)) → z n ≤ x → pl n z v x = v n
  | 0, _, _ => by simp [pl]
  | n + 1, h, hx => by
    have := h n (by omega)
    rw [pl_succ, pl_right (fun g hg => h g (by omega)) (by linarith), rmp, if_neg (by linarith), if_pos hx]; ring
theorem pl_left {n : ℕ} {z v : ℕ → ℝ} {x : ℝ} (h : ∀ g < n, z g < z (g + 1)) (hx : x ≤ z 0) : pl n z v x = v 0 := by
  have m : ∀ g ≤ n, z 0 ≤ z g := fun g => by
    induction g with
    | zero => intro _; exact le_rfl
    | succ g ih => intro hg; exact (ih (by omega)).trans (h g (by omega)).le
  unfold pl
  rw [sum_eq_zero fun g hg => ?_, add_zero]
  rw [rmp, if_pos (hx.trans (m g (mem_range.1 hg).le)), mul_zero]
/-- **on a cell** -/
theorem pl_cell {z v : ℕ → ℝ} {x : ℝ} {c : ℕ} : ∀ {n : ℕ}, (∀ g < n, z g < z (g + 1)) → c < n → z c ≤ x → x ≤ z (c + 1) →
    pl n z v x = (1 - (x - z c) / (z (c + 1) - z c)) * v c + (x - z c) / (z (c + 1) - z c) * v (c + 1)
  | n + 1, h, hc, h0, h1 => by
    rw [pl_succ]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hc) with e | e
    · have m : ∀ g, c + 1 ≤ g → g ≤ n → z (c + 1) ≤ z g := fun g => by
        induction g with
        | zero => intro h; omega
        | succ g ih =>
          intro hg hg'
          rcases Nat.lt_or_eq_of_le hg with e' | e'
          · exact (ih (by omega) (by omega)).trans (h g (by omega)).le
          · rw [e']
      rw [pl_cell (fun g hg => h g (by omega)) e h0 h1, rmp, if_pos (h1.trans (m n e le_rfl))]; ring
    · subst e
      have := h c (by omega)
      rw [pl_right (fun g hg => h g (by omega)) h0]
      have e : rmp (z c) (z (c + 1)) x = (x - z c) / (z (c + 1) - z c) := by
        unfold rmp
        split_ifs with a b
        · rw [le_antisymm a h0]; simp
        · rw [le_antisymm h1 b, div_self (by linarith)]
        · rfl
      rw [e]; ring

/-- the place `a` in the cell `c` gives the value of every function at `x` -/
def At (n : ℕ) (z : ℕ → ℝ) (x : ℝ) (c : ℕ) (a : ℝ) : Prop := c < n ∧ a ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ v : ℕ → ℝ, pl n z v x = (1 - a) * v c + a * v (c + 1)
theorem at_cell {n c : ℕ} {z : ℕ → ℝ} {x : ℝ} (h : ∀ g < n, z g < z (g + 1)) (hc : c < n) (h0 : z c ≤ x) (h1 : x ≤ z (c + 1)) : At n z x c ((x - z c) / (z (c + 1) - z c)) := by
  have := sub_pos.2 (h c hc)
  exact ⟨hc, ⟨div_nonneg (by linarith) this.le, (div_le_one this).2 (by linarith)⟩, fun v => pl_cell h hc h0 h1⟩
theorem cell_ex {z : ℕ → ℝ} {x : ℝ} : ∀ n : ℕ, z 0 ≤ x → x < z n → ∃ c < n, z c ≤ x ∧ x ≤ z (c + 1)
  | 0, h0, h1 => by linarith
  | n + 1, h0, h1 => by
    by_cases h : x < z n
    · obtain ⟨c, hc, h⟩ := cell_ex n h0 h; exact ⟨c, by omega, h⟩
    · exact ⟨n, by omega, not_lt.1 h, h1.le⟩
theorem at_ex {n : ℕ} {z : ℕ → ℝ} (hn : 0 < n) (h : ∀ g < n, z g < z (g + 1)) (x : ℝ) : ∃ c a, At n z x c a := by
  by_cases h0 : x ≤ z 0
  · exact ⟨0, 0, hn, by simp, fun v => by rw [pl_left h h0]; ring⟩
  by_cases h1 : z n ≤ x
  · refine ⟨n - 1, 1, by omega, by simp, fun v => ?_⟩
    rw [pl_right h h1, Nat.sub_add_cancel hn]; ring
  · obtain ⟨c, hc, a, b⟩ := cell_ex n (not_le.1 h0).le (not_le.1 h1)
    exact ⟨c, _, at_cell h hc a b⟩
/-- the interpolation of `2`-parameter values -/
noncomputable def pl2 (n : ℕ) (z : ℕ → ℝ) (v : ℕ → ℕ → ℝ) (x y : ℝ) : ℝ := pl n z (fun k => pl n z (v k) y) x
/-- average over the corners -/
def bl (v : ℕ → ℕ → ℝ) (c c' : ℕ) (a b : ℝ) : ℝ :=
  (1 - a) * (1 - b) * v c c' + (1 - a) * b * v c (c' + 1) + a * (1 - b) * v (c + 1) c' + a * b * v (c + 1) (c' + 1)
theorem pl2_at {n : ℕ} {z : ℕ → ℝ} {x y : ℝ} {c c' : ℕ} {a b : ℝ} (h : At n z x c a) (h' : At n z y c' b) (v : ℕ → ℕ → ℝ) : pl2 n z v x y = bl v c c' a b := by
  unfold pl2 bl; rw [h.2.2, h'.2.2, h'.2.2]; ring
theorem bl_mono {v w : ℕ → ℕ → ℝ} {c c' : ℕ} {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (h : ∀ k ≤ c + 1, ∀ l ≤ c' + 1, v k l ≤ w k l) : bl v c c' a b ≤ bl w c c' a b := by
  have a0 := ha.1; have a1 := sub_nonneg.2 ha.2; have b0 := hb.1; have b1 := sub_nonneg.2 hb.2
  unfold bl
  gcongr <;> exact h _ (by omega) _ (by omega)
theorem pl2_mono {n : ℕ} {z : ℕ → ℝ} (hn : 0 < n) (hz : ∀ g < n, z g < z (g + 1)) {v w : ℕ → ℕ → ℝ} (h : ∀ k ≤ n, ∀ l ≤ n, v k l ≤ w k l) (x y : ℝ) :
    pl2 n z v x y ≤ pl2 n z w x y := by
  obtain ⟨c, a, hc⟩ := at_ex hn hz x; obtain ⟨c', b, hc'⟩ := at_ex hn hz y
  have := hc.1; have := hc'.1
  rw [pl2_at hc hc', pl2_at hc hc']
  exact bl_mono hc.2.1 hc'.2.1 fun k hk l hl => h k (by omega) l (by omega)
theorem pl2_lin {n : ℕ} {z : ℕ → ℝ} (hn : 0 < n) (hz : ∀ g < n, z g < z (g + 1)) (v w : ℕ → ℕ → ℝ) (α β γ x y : ℝ) :
    pl2 n z (fun k l => α * v k l + β * w k l + γ) x y = α * pl2 n z v x y + β * pl2 n z w x y + γ := by
  obtain ⟨c, a, hc⟩ := at_ex hn hz x; obtain ⟨c', b, hc'⟩ := at_ex hn hz y
  simp only [pl2_at hc hc', bl]; ring
theorem pl2_swap {n : ℕ} {z : ℕ → ℝ} (hn : 0 < n) (hz : ∀ g < n, z g < z (g + 1)) (v : ℕ → ℕ → ℝ) (hv : ∀ k l, v k l = v l k) (x y : ℝ) : pl2 n z v x y = pl2 n z v y x := by
  obtain ⟨c, a, hc⟩ := at_ex hn hz x; obtain ⟨c', b, hc'⟩ := at_ex hn hz y
  rw [pl2_at hc hc', pl2_at hc' hc, bl, bl, hv c' c, hv c' (c + 1), hv (c' + 1) c, hv (c' + 1) (c + 1)]; ring
/-- on a part `[x0, x1]` of a cell the function is affine -/
theorem pl_sub {n c : ℕ} {z v : ℕ → ℝ} (h : ∀ g < n, z g < z (g + 1)) (hc : c < n) {x0 x1 s : ℝ} (h0 : z c ≤ x0) (h1 : x1 ≤ z (c + 1)) (h01 : x0 ≤ x1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    pl n z v ((1 - s) * x0 + s * x1) = (1 - s) * pl n z v x0 + s * pl n z v x1 := by
  have a := mul_nonneg hs.1 (sub_nonneg.2 h01)
  have b := mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 h01)
  have := sub_pos.2 (h c hc)
  rw [pl_cell h hc h0 (by linarith), pl_cell h hc (by linarith) h1, pl_cell h hc (by nlinarith) (by nlinarith)]
  field_simp; ring
theorem pl2_sub {n c c' : ℕ} {z : ℕ → ℝ} (v : ℕ → ℕ → ℝ) (hn : 0 < n) (h : ∀ g < n, z g < z (g + 1)) (hc : c < n) (hc' : c' < n) {x0 x1 s y0 y1 s' : ℝ}
    (h0 : z c ≤ x0) (h1 : x1 ≤ z (c + 1)) (h01 : x0 ≤ x1) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (h0' : z c' ≤ y0) (h1' : y1 ≤ z (c' + 1)) (h01' : y0 ≤ y1) (hs' : s' ∈ Set.Icc (0 : ℝ) 1) :
    pl2 n z v ((1 - s) * x0 + s * x1) ((1 - s') * y0 + s' * y1) =
      (1 - s) * (1 - s') * pl2 n z v x0 y0 + (1 - s) * s' * pl2 n z v x0 y1 + s * (1 - s') * pl2 n z v x1 y0 + s * s' * pl2 n z v x1 y1 := by
  unfold pl2
  rw [pl_sub h hc h0 h1 h01 hs]
  have e : ∀ x, pl n z (fun k => pl n z (v k) ((1 - s') * y0 + s' * y1)) x = (1 - s') * pl n z (fun k => pl n z (v k) y0) x + s' * pl n z (fun k => pl n z (v k) y1) x := fun x => by
    obtain ⟨d, a, hd⟩ := at_ex hn h x
    simp only [hd.2.2, pl_sub h hc' h0' h1' h01' hs']; ring
  rw [e, e]; ring

/-! ## Cosines -/
theorem cos_conv (σ : ℝ) (hσ : |σ| ≤ 1) : ConvexOn ℝ Set.univ fun x : ℝ => x ^ 2 / 2 + σ * cos x := by
  have d1 : deriv (fun x : ℝ => x ^ 2 / 2 + σ * cos x) = fun x => x - σ * sin x := by
    funext x
    have h : HasDerivAt (fun x : ℝ => x ^ 2 / 2 + σ * cos x) (2 * x / 2 + σ * (-sin x)) x := by
      refine HasDerivAt.add ?_ ((hasDerivAt_cos x).const_mul σ)
      have := (hasDerivAt_pow 2 x).div_const 2
      simpa using this
    rw [h.deriv]; ring
  refine convexOn_of_deriv2_nonneg convex_univ (by fun_prop) (by fun_prop) (by rw [d1]; fun_prop) fun x _ => ?_
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id]
  rw [d1]
  have h : HasDerivAt (fun x : ℝ => x - σ * sin x) (1 - σ * cos x) x := (hasDerivAt_id x).sub ((hasDerivAt_sin x).const_mul σ)
  rw [h.deriv]
  have : |σ * cos x| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ hσ (abs_nonneg _) (abs_cos_le_one x)
  linarith [le_abs_self (σ * cos x)]
theorem cos_chord {σ : ℝ} (hσ : |σ| ≤ 1) (a h : ℝ) {g : ℝ} (hg : g ∈ Set.Icc (0 : ℝ) 1) :
    σ * cos (a + g * h) ≤ (1 - g) * (σ * cos a) + g * (σ * cos (a + h)) + h ^ 2 / 8 := by
  have := (cos_conv σ hσ).2 (Set.mem_univ a) (Set.mem_univ (a + h)) (by linarith [hg.2] : (0 : ℝ) ≤ 1 - g) hg.1 (by ring)
  simp only [smul_eq_mul] at this
  rw [show (1 - g) * a + g * (a + h) = a + g * h by ring] at this
  nlinarith [mul_nonneg (sq_nonneg (2 * g - 1)) (sq_nonneg h)]

/-! ## The certificate -/
/-- node -/
noncomputable def nd (N : Array ℕ) (k : ℕ) : ℝ := (N[k]! : ℝ) / 2 ^ 28
/-- an entry of the factor -/
noncomputable def Cer.ell (c : Cer) (m r k : ℕ) : ℝ := (((c.L[m]!)[k]!)[r]! : ℝ) / 2 ^ 16
/-- **the certificate** -/
noncomputable def Cer.cert (c : Cer) : PartB.Cert where
  NM := c.NM
  R := c.R
  φ m r p := pl (c.N.size - 1) (nd c.N) (c.ell m r) p
  κ r := (c.kap[r]! : ℝ) / 2 ^ 16
/-- the kernel at nodes -/
noncomputable def Cer.Pn (c : Cer) (u : ℝ) (k l : ℕ) : ℝ := ∑ m ∈ range c.NM, (c.mat m k l : ℝ) / 2 ^ 32 * (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval u

theorem dot_eq (a b : Array ℤ) : ∀ (n : ℕ) (z : ℤ), dot a b n z = z + ∑ r ∈ range n, a[r]! * b[r]!
  | 0, z => by simp [dot]
  | n + 1, z => by rw [dot, dot_eq a b n, sum_range_succ]; ring
theorem mat_eq (c : Cer) (m k l : ℕ) : (c.mat m k l : ℝ) / 2 ^ 32 = ∑ r ∈ range c.R, c.ell m r k * c.ell m r l := by
  unfold Cer.mat Cer.ell; rw [dot_eq]; push_cast; rw [zero_add, sum_div]
  exact sum_congr rfl fun r _ => by ring
theorem mat_comm (c : Cer) (m k l : ℕ) : c.mat m k l = c.mat m l k := by
  unfold Cer.mat; rw [dot_eq, dot_eq]; simp only [mul_comm]
/-- the nodes of the certificate are in order -/
def Cer.Ord (c : Cer) : Prop := 0 < c.N.size - 1 ∧ ∀ g < c.N.size - 1, nd c.N g < nd c.N (g + 1)
theorem cert_P (c : Cer) (h : c.Ord) (x y u : ℝ) : c.cert.P x y u = pl2 (c.N.size - 1) (nd c.N) (c.Pn u) x y := by
  obtain ⟨d, a, hd⟩ := at_ex h.1 h.2 x; obtain ⟨d', b, hd'⟩ := at_ex h.1 h.2 y
  rw [pl2_at hd hd']
  unfold PartB.Cert.P Cer.cert bl Cer.Pn
  simp only [hd.2.2, hd'.2.2, mat_eq, mul_sum, sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun m _ => sum_congr rfl fun r _ => by ring

/-! ## The rows of the kernels -/
theorem ksum_eq (A O d : Array ℕ) (t : ℕ) : ∀ (n z : ℕ), ksum A O d t n z = z + ∑ m ∈ range n, A[m]! * d[(m * t + O[m]!) % 2048]!
  | 0, z => by simp [ksum]
  | n + 1, z => by rw [ksum, ksum_eq A O d t n, sum_range_succ]; ring
theorem esum_eq (A : Array ℕ) : ∀ (n z : ℕ), esum A n z = z + ∑ m ∈ range n, A[m]! * (79 * (m * m))
  | 0, z => by simp [esum]
  | n + 1, z => by rw [esum, esum_eq A n, sum_range_succ]; ring
theorem asum_eq (A : Array ℕ) : ∀ (n z : ℕ), asum A n z = z + ∑ m ∈ range n, (A[m]! - 1)
  | 0, z => by simp [asum]
  | n + 1, z => by rw [asum, asum_eq A n, sum_range_succ]; ring

theorem cos_mod (a : ℕ) : cos (((a % 2048 : ℕ) : ℝ) * π / 1024) = cos (a * π / 1024) := by
  have e : (a : ℝ) = ((a % 2048 : ℕ) : ℝ) + 2048 * ((a / 2048 : ℕ) : ℝ) := by exact_mod_cast (Nat.mod_add_div a 2048).symm
  rw [show (a : ℝ) * π / 1024 = ((a % 2048 : ℕ) : ℝ) * π / 1024 + ((a / 2048 : ℕ) : ℝ) * (2 * π) by rw [e]; push_cast; ring, cos_add_nat_mul_two_pi]

/-- the estimate for one mode -/
theorem mode_ok (M : ℤ) (m t : ℕ) : 2 ^ 50 * ((M : ℝ) / 2 ^ 32 * cos (m * (t * π / 1024)) + |(M : ℝ) / 2 ^ 32| * (m * (π / 1024)) ^ 2 / 8) ≤
    ((M.natAbs / 256 + 1 : ℕ) : ℝ) * (mkCd[(m * t + if M < 0 then 1024 else 0) % 2048]! : ℕ) + ((M.natAbs / 256 + 1 : ℕ) : ℝ) * (79 * (m * m)) - ((M.natAbs / 256 : ℕ) : ℝ) * 67108864 := by
  have hd := mkCd_ok (Nat.mod_lt (m * t + if M < 0 then 1024 else 0) (by norm_num : 0 < 2048))
  rw [cos_mod] at hd
  generalize (mkCd[(m * t + if M < 0 then 1024 else 0) % 2048]! : ℕ) = d at *
  have n0 : ((M.natAbs : ℕ) : ℝ) = |(M : ℝ)| := by rw [Nat.cast_natAbs]; simp
  have n1 : ((M.natAbs / 256 : ℕ) : ℝ) * 256 ≤ |(M : ℝ)| := by rw [← n0]; exact_mod_cast Nat.div_mul_le_self _ _
  have n2 : |(M : ℝ)| ≤ ((M.natAbs / 256 + 1 : ℕ) : ℝ) * 256 := by rw [← n0]; exact_mod_cast (Nat.lt_div_mul_add (a := M.natAbs) (b := 256) (by norm_num)).le.trans (by rw [add_mul, one_mul])
  have ad : |(M : ℝ) / 2 ^ 32| = |(M : ℝ)| / 2 ^ 32 := by rw [abs_div, abs_of_pos (a := (2 : ℝ) ^ 32) (by positivity)]
  have hp : (π / 1024) ^ 2 / 8 * 2 ^ 26 ≤ 79 := by have := pi_lt_d4; have := pi_pos; rw [div_pow]; nlinarith
  have key : (M : ℝ) * cos (m * (t * π / 1024)) = |(M : ℝ)| * cos (((m * t + if M < 0 then 1024 else 0 : ℕ) : ℝ) * π / 1024) := by
    split_ifs with h
    · rw [abs_of_neg (by exact_mod_cast h), show ((m * t + 1024 : ℕ) : ℝ) * π / 1024 = m * (t * π / 1024) + π by push_cast; ring, cos_add_pi]; ring
    · rw [abs_of_nonneg (by exact_mod_cast not_lt.1 h), show ((m * t + 0 : ℕ) : ℝ) * π / 1024 = m * (t * π / 1024) by push_cast; ring]
  generalize cos (((m * t + if M < 0 then 1024 else 0 : ℕ) : ℝ) * π / 1024) = u at *
  rw [ad, div_mul_eq_mul_div, key]
  generalize |(M : ℝ)| = B at *
  rw [show ((M.natAbs / 256 + 1 : ℕ) : ℝ) = ((M.natAbs / 256 : ℕ) : ℝ) + 1 by push_cast; ring] at *
  generalize ((M.natAbs / 256 : ℕ) : ℝ) = A at *
  have B0 : 0 ≤ B := by rw [← n0]; positivity
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have p1 := mul_le_mul_of_nonneg_left hd B0
  have p2 := mul_le_mul_of_nonneg_right n2 d0
  have m0 : (0 : ℝ) ≤ m * m := by positivity
  have p3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp m0) B0
  have p4 := mul_le_mul_of_nonneg_right n2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 79) m0)
  have e : 2 ^ 50 * (B * u / 2 ^ 32 + B / 2 ^ 32 * (m * (π / 1024)) ^ 2 / 8) = (B * (2 ^ 26 * (1 + u)) + B * (m * m * ((π / 1024) ^ 2 / 8 * 2 ^ 26))) / 2 ^ 8 - B * 2 ^ 18 := by ring
  rw [e]; linarith

theorem krow_get {c : Cer} {d : Array ℕ} {o k l t : ℕ} (h : t ≤ 1024) : (c.krow d o k l)[t]! =
    ((o * 17179869184 + ∑ m ∈ range c.NM, ((c.mat m k l).natAbs / 256 + 1) * (79 * (m * m))) +
      ∑ m ∈ range c.NM, ((c.mat m k l).natAbs / 256 + 1) * d[(m * t + if c.mat m k l < 0 then 1024 else 0) % 2048]! - (∑ m ∈ range c.NM, (c.mat m k l).natAbs / 256) * 67108864) / 17179869184 + 1 := by
  have hA : ∀ m < c.NM, (((Array.range c.NM).map fun m => c.mat m k l).map fun x => x.natAbs / 256 + 1)[m]! = (c.mat m k l).natAbs / 256 + 1 := fun m hm => by
    rw [getElem!_pos _ m (by simpa using hm)]; simp
  have hO : ∀ m < c.NM, (((Array.range c.NM).map fun m => c.mat m k l).map fun x => if x < 0 then 1024 else 0)[m]! = if c.mat m k l < 0 then 1024 else 0 := fun m hm => by
    rw [getElem!_pos _ m (by simpa using hm)]; simp
  unfold Cer.krow
  dsimp only
  rw [map_range_get _ (by omega), ksum_eq, esum_eq, asum_eq, zero_add, zero_add]
  generalize Array.map (fun x : ℤ => x.natAbs / 256 + 1) _ = A at *
  generalize Array.map (fun x : ℤ => if x < 0 then 1024 else 0) _ = O at *
  have e1 : ∑ m ∈ range c.NM, A[m]! * (79 * (m * m)) = ∑ m ∈ range c.NM, ((c.mat m k l).natAbs / 256 + 1) * (79 * (m * m)) := sum_congr rfl fun m hm => by rw [hA m (mem_range.1 hm)]
  have e2 : ∑ m ∈ range c.NM, A[m]! * d[(m * t + O[m]!) % 2048]! = ∑ m ∈ range c.NM, ((c.mat m k l).natAbs / 256 + 1) * d[(m * t + if c.mat m k l < 0 then 1024 else 0) % 2048]! :=
    sum_congr rfl fun m hm => by rw [hA m (mem_range.1 hm), hO m (mem_range.1 hm)]
  have e3 : ∑ m ∈ range c.NM, (A[m]! - 1) = ∑ m ∈ range c.NM, (c.mat m k l).natAbs / 256 := sum_congr rfl fun m hm => by rw [hA m (mem_range.1 hm)]; rfl
  rw [e1, e2, e3]

theorem row_fin {o E D A : ℕ} {x : ℝ} (key : 2 ^ 50 * x ≤ (D : ℝ) + E - A) : 2 ^ 16 * x + o ≤ (((o * 17179869184 + E + D - A) / 17179869184 + 1 : ℕ) : ℝ) := by
  have f1 : (o * 17179869184 + E + D : ℝ) ≤ ((o * 17179869184 + E + D - A : ℕ) : ℝ) + A := by exact_mod_cast le_tsub_add
  have f2 : ((o * 17179869184 + E + D - A : ℕ) : ℝ) ≤ (((o * 17179869184 + E + D - A) / 17179869184 + 1 : ℕ) : ℝ) * 17179869184 := by
    exact_mod_cast (Nat.lt_div_mul_add (a := o * 17179869184 + E + D - A) (b := 17179869184) (by norm_num)).le.trans (by rw [add_mul, one_mul])
  norm_num at key f1 f2 ⊢
  linarith
/-- the error of the chords -/
noncomputable def Cer.En (c : Cer) (k l : ℕ) : ℝ := ∑ m ∈ range c.NM, |(c.mat m k l : ℝ) / 2 ^ 32| * (m * (π / 1024)) ^ 2 / 8
theorem Pn_cos (c : Cer) (k l : ℕ) (θ : ℝ) : c.Pn (cos θ) k l = ∑ m ∈ range c.NM, (c.mat m k l : ℝ) / 2 ^ 32 * cos (m * θ) :=
  sum_congr rfl fun m _ => by rw [Polynomial.Chebyshev.T_real_cos]; rfl
/-- **an entry of a row** -/
theorem krow_ok (c : Cer) (o k l : ℕ) {t : ℕ} (h : t ≤ 1024) : 2 ^ 16 * (c.Pn (cos (t * π / 1024)) k l + c.En k l) + o ≤ (c.krow mkCd o k l)[t]! := by
  rw [krow_get h, Pn_cos, Cer.En, ← sum_add_distrib]
  have key := sum_le_sum fun m (_ : m ∈ range c.NM) => mode_ok (c.mat m k l) m t
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum] at key
  generalize ∑ m ∈ range c.NM, ((c.mat m k l : ℝ) / 2 ^ 32 * cos (m * (t * π / 1024)) + |(c.mat m k l : ℝ) / 2 ^ 32| * (m * (π / 1024)) ^ 2 / 8) = x at *
  have e1 : ((∑ m ∈ range c.NM, ((c.mat m k l).natAbs / 256 + 1) * (79 * (m * m)) : ℕ) : ℝ) = ∑ m ∈ range c.NM, (((c.mat m k l).natAbs / 256 + 1 : ℕ) : ℝ) * (79 * (m * m)) := by push_cast; rfl
  have e2 : ((∑ m ∈ range c.NM, ((c.mat m k l).natAbs / 256 + 1) * mkCd[(m * t + if c.mat m k l < 0 then 1024 else 0) % 2048]! : ℕ) : ℝ) =
    ∑ m ∈ range c.NM, (((c.mat m k l).natAbs / 256 + 1 : ℕ) : ℝ) * (mkCd[(m * t + if c.mat m k l < 0 then 1024 else 0) % 2048]! : ℕ) := by rw [Nat.cast_sum]; exact sum_congr rfl fun m _ => by rw [Nat.cast_mul]
  have e3 : (((∑ m ∈ range c.NM, (c.mat m k l).natAbs / 256) * 67108864 : ℕ) : ℝ) = ∑ m ∈ range c.NM, (((c.mat m k l).natAbs / 256 : ℕ) : ℝ) * 67108864 := by rw [Nat.cast_mul, Nat.cast_sum, sum_mul]; norm_num
  rw [← e1, ← e2, ← e3] at key
  exact row_fin key

/-- **between the angles** -/
theorem krow_lin (c : Cer) (o k l : ℕ) {t : ℕ} (h : t < 1024) {g : ℝ} (hg : g ∈ Set.Icc (0 : ℝ) 1) :
    2 ^ 16 * c.Pn (cos ((t + g) * π / 1024)) k l + o ≤ (1 - g) * (c.krow mkCd o k l)[t]! + g * (c.krow mkCd o k l)[t + 1]! := by
  have a := mul_le_mul_of_nonneg_left (krow_ok c o k l h.le) (sub_nonneg.2 hg.2)
  have b := mul_le_mul_of_nonneg_left (krow_ok c o k l (Nat.succ_le_of_lt h)) hg.1
  have key : c.Pn (cos ((t + g) * π / 1024)) k l ≤ (1 - g) * c.Pn (cos (t * π / 1024)) k l + g * c.Pn (cos (((t + 1 : ℕ) : ℝ) * π / 1024)) k l + c.En k l := by
    rw [Pn_cos, Pn_cos, Pn_cos, Cer.En, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun m _ => ?_
    generalize (c.mat m k l : ℝ) / 2 ^ 32 = M
    have e : (m : ℝ) * ((t + g) * π / 1024) = m * (t * π / 1024) + g * (m * (π / 1024)) := by ring
    have e' : (m : ℝ) * (((t + 1 : ℕ) : ℝ) * π / 1024) = m * (t * π / 1024) + m * (π / 1024) := by push_cast; ring
    rw [e, e']
    rcases le_total 0 M with h | h
    · have := mul_le_mul_of_nonneg_left (cos_chord (σ := 1) (by simp) (m * (t * π / 1024)) (m * (π / 1024)) hg) h
      rw [abs_of_nonneg h]; linarith
    · have := mul_le_mul_of_nonneg_left (cos_chord (σ := -1) (by simp) (m * (t * π / 1024)) (m * (π / 1024)) hg) (neg_nonneg.2 h)
      rw [abs_of_nonpos h]; linarith
  linarith
end SigmaFifteen.Tri.K
