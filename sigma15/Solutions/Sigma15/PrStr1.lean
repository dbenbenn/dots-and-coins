import Solutions.Sigma15.PrPair
import Solutions.Sigma15.PrDefS
/-!
# The compiled checker for pairs: strings of the bound from finer tiles, real numbers
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Pr
open MeasureTheory SigmaFourteen Finset Tile

/-- entry `j` mod `N` -/
def zi (N : ℕ) (a : Array ℤ) (j : ℤ) : ℤ := gi a (pl N j)
theorem zz {N : ℕ} (hN : 0 < N) (a : Array ℤ) {m : ℕ} {j : ℤ} (h : (m : ℤ) ≡ j [ZMOD N]) : gi a (m % N) = zi N a j := by
  unfold zi; rw [pl_eq hN h]
theorem zi_tab {N : ℕ} (hN : 0 < N) (f : ℕ → ℤ) (j : ℤ) : zi N (tab N f) j = f (pl N j) := tab_lt _ _ (pl_lt hN j)
theorem pl_mod {N : ℕ} (hN : 0 < N) (j : ℤ) : ((pl N j : ℕ) : ℤ) ≡ j [ZMOD N] := by rw [pl_cast hN]; exact Int.mod_modEq _ _
theorem zi_per (N : ℕ) (a : Array ℤ) (j : ℤ) : zi N a (j + N) = zi N a j := by unfold zi pl; rw [Int.add_emod_right]
def lp (p x y : ℝ) : ℝ := (1 - p) * x + p * y

/-! ### Variances -/
theorem mean4 {w1 w2 w3 w4 : ℝ} (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) (h3 : 0 ≤ w3) (h4 : 0 ≤ w4) (hs : w1 + w2 + w3 + w4 = 1) {x1 x2 x3 x4 M : ℝ} (a1 : x1 ≤ M) (a2 : x2 ≤ M) (a3 : x3 ≤ M) (a4 : x4 ≤ M) :
    w1 * x1 + w2 * x2 + w3 * x3 + w4 * x4 ≤ M := by
  have e : M = w1 * M + w2 * M + w3 * M + w4 * M := by linear_combination (-M) * hs
  rw [e]; gcongr
/-- Popoviciu's bound for four values -/
theorem popo {w1 w2 w3 w4 : ℝ} (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) (h3 : 0 ≤ w3) (h4 : 0 ≤ w4) (hs : w1 + w2 + w3 + w4 = 1) {z1 z2 z3 z4 g1 g2 g3 g4 F lo hi : ℝ}
    (b1 : z1 ≤ hi ∧ lo ≤ z1) (b2 : z2 ≤ hi ∧ lo ≤ z2) (b3 : z3 ≤ hi ∧ lo ≤ z3) (b4 : z4 ≤ hi ∧ lo ≤ z4) (f1 : g1 - z1 * z1 ≤ F) (f2 : g2 - z2 * z2 ≤ F) (f3 : g3 - z3 * z3 ≤ F) (f4 : g4 - z4 * z4 ≤ F) :
    4 * (w1 * g1 + w2 * g2 + w3 * g3 + w4 * g4 - (w1 * z1 + w2 * z2 + w3 * z3 + w4 * z4) ^ 2) ≤ 4 * F + (hi - lo) * (hi - lo) ∧
      w1 * z1 + w2 * z2 + w3 * z3 + w4 * z4 ≤ hi ∧ lo ≤ w1 * z1 + w2 * z2 + w3 * z3 + w4 * z4 := by
  have c : ∀ z : ℝ, z ≤ hi ∧ lo ≤ z → z * z ≤ (lo + hi) * z - lo * hi := fun z h => by nlinarith [mul_nonneg (sub_nonneg.2 h.1) (sub_nonneg.2 h.2)]
  have mF := mean4 h1 h2 h3 h4 hs f1 f2 f3 f4
  have mh := mean4 h1 h2 h3 h4 hs b1.1 b2.1 b3.1 b4.1
  have ml := mean4 h1 h2 h3 h4 hs (neg_le_neg b1.2) (neg_le_neg b2.2) (neg_le_neg b3.2) (neg_le_neg b4.2)
  have mP := add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (c z1 b1) h1) (mul_le_mul_of_nonneg_left (c z2 b2) h2)) (mul_le_mul_of_nonneg_left (c z3 b3) h3)) (mul_le_mul_of_nonneg_left (c z4 b4) h4)
  have mP' : w1 * (z1 * z1) + w2 * (z2 * z2) + w3 * (z3 * z3) + w4 * (z4 * z4) ≤ (lo + hi) * (w1 * z1 + w2 * z2 + w3 * z3 + w4 * z4) - lo * hi :=
    mP.trans (le_of_eq (by linear_combination (-(lo * hi)) * hs))
  refine ⟨?_, mh, by linarith⟩
  generalize w1 * z1 + w2 * z2 + w3 * z3 + w4 * z4 = Z at mP' ⊢
  linarith [sq_nonneg (lo + hi - 2 * Z)]
theorem abs_mid {c Z lo hi : ℝ} (h1 : Z ≤ hi) (h2 : lo ≤ Z) : |c - 2 * Z| ≤ max |c - 2 * lo| |c - 2 * hi| := by
  rcases le_total 0 (c - 2 * Z) with h | h
  · rw [abs_of_nonneg h]; exact le_max_of_le_left (le_trans (by linarith) (le_abs_self _))
  · rw [abs_of_nonpos h]; exact le_max_of_le_right (le_trans (by linarith) (neg_le_abs _))
theorem mul_err {x e a b : ℝ} (h : |x| ≤ e) (h' : |a| ≤ b) : x * a ≤ e * b :=
  (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul h h' (abs_nonneg _) ((abs_nonneg _).trans h))
/-- values with errors `x`, `y` -/
theorem q4_err {D tn G Z x y F ed ee lo hi : ℝ} (ht : 0 ≤ tn) (h : 4 * (G - Z ^ 2) ≤ 4 * F + (hi - lo) * (hi - lo)) (h1 : Z ≤ hi) (h2 : lo ≤ Z) (hx : |x| ≤ ed) (hy : |y| ≤ ee) :
    4 * (G + D * (1048576 * x + tn * tn * y) - (Z + (1024 * x + tn * y)) ^ 2) ≤ 4 * F + (hi - lo) * (hi - lo) +
      4 * (1024 * ed * max |1024 * D - 2 * lo| |1024 * D - 2 * hi| + tn * ee * max |tn * D - 2 * lo| |tn * D - 2 * hi|) := by
  have e1 := mul_err hx (abs_mid (c := 1024 * D) h1 h2)
  have e2 := mul_le_mul_of_nonneg_left (mul_err hy (abs_mid (c := tn * D) h1 h2)) ht
  generalize max |1024 * D - 2 * lo| |1024 * D - 2 * hi| = m1 at *
  generalize max |tn * D - 2 * lo| |tn * D - 2 * hi| = m2 at *
  linarith [sq_nonneg (1024 * x + tn * y)]
theorem q4_ok {D tn d1 d2 d3 d4 e1 e2 e3 e4 ed ee : ℤ} (ht : 0 ≤ tn) {w1 w2 w3 w4 : ℝ} (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) (h3 : 0 ≤ w3) (h4 : 0 ≤ w4) (hs : w1 + w2 + w3 + w4 = 1) {d e : ℝ}
    (hd : |d - (w1 * d1 + w2 * d2 + w3 * d3 + w4 * d4)| ≤ ed) (he : |e - (w1 * e1 + w2 * e2 + w3 * e3 + w4 * e4)| ≤ ee) :
    4 * (D * (1048576 * d + tn * tn * e) - (1024 * d + tn * e) ^ 2) ≤ (q4 D tn d1 d2 d3 d4 e1 e2 e3 e4 ed ee : ℝ) := by
  have ia : ∀ x : ℤ, ((iabs x : ℤ) : ℝ) = |(x : ℝ)| := fun x => by unfold iabs; rw [Int.natCast_natAbs, Int.cast_abs]
  have ht' : (0 : ℝ) ≤ tn := by exact_mod_cast ht
  unfold q4
  push_cast
  simp only [ia]
  push_cast
  have P := popo h1 h2 h3 h4 hs (z1 := 1024 * d1 + tn * e1) (z2 := 1024 * d2 + tn * e2) (z3 := 1024 * d3 + tn * e3) (z4 := 1024 * d4 + tn * e4)
    (g1 := D * (1048576 * d1 + tn * tn * e1)) (g2 := D * (1048576 * d2 + tn * tn * e2)) (g3 := D * (1048576 * d3 + tn * tn * e3)) (g4 := D * (1048576 * d4 + tn * tn * e4))
    ⟨(le_max_left _ _).trans (le_max_left _ _), (min_le_left _ _).trans (min_le_left _ _)⟩ ⟨(le_max_right _ _).trans (le_max_left _ _), (min_le_left _ _).trans (min_le_right _ _)⟩
    ⟨(le_max_left _ _).trans (le_max_right _ _), (min_le_right _ _).trans (min_le_left _ _)⟩ ⟨(le_max_right _ _).trans (le_max_right _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
    ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _)) ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
  refine le_trans (le_of_eq ?_) (q4_err (D := D) ht' P.1 P.2.1 P.2.2 hd he)
  ring

theorem vOK_ok {U D tn w q : ℤ} (hU : 0 < U) (hD : 0 < D) (ht : 0 ≤ tn) (h : vOK U D tn w q = true) {d e : ℝ} (he : 0 ≤ e)
    (hq : 4 * (D * (1048576 * (D * d) + tn * tn * (D * e)) - (1024 * (D * d) + tn * (D * e)) ^ 2) ≤ (q : ℝ)) : √(varE (tn / 1024) d e) ≤ w / U := by
  have hU' : (0 : ℝ) < U := by exact_mod_cast hU
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have ht' : (0 : ℝ) ≤ tn := by exact_mod_cast ht
  simp only [vOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨h0, h⟩ := h
  have h0' : (0 : ℝ) ≤ w := by exact_mod_cast h0
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rcases h with ⟨h1, h2⟩ | h
  · have h1' : (U : ℝ) ≤ 2 * w := by exact_mod_cast h1
    have h2' : (tn : ℝ) / 1024 ≤ 1 := by rw [div_le_one (by norm_num)]; exact_mod_cast h2
    have h3 : (1 / 2 : ℝ) ≤ w / U := by rw [div_le_div_iff₀ (by norm_num) hU']; linarith
    have h4 : varE (tn / 1024) d e ≤ 1 / 4 := by
      set t : ℝ := tn / 1024
      have t0 : 0 ≤ t := by positivity
      have : t ^ 2 * e ≤ t * e := by nlinarith [mul_nonneg t0 he, mul_nonneg (mul_nonneg t0 he) (sub_nonneg.2 h2')]
      unfold varE; nlinarith [sq_nonneg (d + t * e - 1 / 2)]
    nlinarith
  · have h' : (U * U * q : ℝ) ≤ 4 * 1048576 * (D * D) * (w * w) := by exact_mod_cast h
    have e1 : varE (tn / 1024) d e * (4 * 1048576 * D ^ 2) = 4 * (D * (1048576 * (D * d) + tn * tn * (D * e)) - (1024 * (D * d) + tn * (D * e)) ^ 2) := by unfold varE; ring
    rw [← e1] at hq
    have h3 := mul_le_mul_of_nonneg_left hq (show 0 ≤ (U : ℝ) * U by positivity)
    have h4 := h3.trans h'
    rw [div_pow, le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < 4 * 1048576 * D ^ 2 by positivity)
    linarith

/-! ### The part over the beginning of a tile, from finer tiles -/
section
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
theorem exc_fine {n K : ℕ} (hK : 0 < K) {f : ℝ → Ω → ℝ} (hf : Ind f) (i : ℤ) {g : ℝ} (hg : g ∈ Set.Icc (0 : ℝ) 1) :
    ∃ s < K, ∃ δ ∈ Set.Icc (0 : ℝ) 1, let a := fun j : ℤ => dig μ (K * n) f j; let c := fun s : ℕ => K * (∑ t ∈ range s, a (K * i + t)) - s * ∑ t ∈ range K, a (K * i + t);
      |K * (K * exc μ n f i g) - ((1 - δ) * c s + δ * c (s + 1))| ≤ K * (a (K * i + s) * (1 - a (K * i + s))) := by
  have hF : Bd1 (fun s => ∫ ω, f (s / (K * n : ℕ)) ω ∂μ) := (hf.bd.comp (c := fun s => s / (K * n : ℕ)) (by fun_prop)).av μ
  have hK' : (0 : ℝ) < K := by positivity
  obtain ⟨s, hs, δ, hδ, e⟩ : ∃ s < K, ∃ δ ∈ Set.Icc (0 : ℝ) 1, K * g = s + δ := by
    obtain ⟨g0, g1⟩ := hg
    rcases g1.lt_or_eq with h | rfl
    · have h0 : 0 ≤ K * g := by positivity
      refine ⟨⌊K * g⌋₊, (Nat.floor_lt h0).2 (by nlinarith), K * g - ⌊K * g⌋₊, ⟨sub_nonneg.2 (Nat.floor_le h0), by linarith [Nat.lt_floor_add_one (K * g)]⟩, by ring⟩
    · exact ⟨K - 1, by omega, 1, ⟨zero_le_one, le_rfl⟩, by rw [Nat.cast_sub hK]; push_cast; ring⟩
  refine ⟨s, hs, δ, hδ, ?_⟩
  intro a c
  have sums : ∀ s : ℕ, ∑ t ∈ range s, a (K * i + t) = ∫ x in ((K * i : ℤ) : ℝ)..((K * i : ℤ) : ℝ) + s, ∫ ω, f (x / (K * n : ℕ)) ω ∂μ := fun s => by
    have h1 := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := fun s => ∫ ω, f (s / (K * n : ℕ)) ω ∂μ)
      (a := fun t : ℕ => ((K * i : ℤ) : ℝ) + t) (n := s) (fun i _ => hF.ii _ _)
    simp only [Nat.cast_zero, add_zero] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun t _ => ?_
    show dig μ (K * n) f ((K * i + t : ℤ) : ℝ) = _
    rw [dig_eq]; push_cast; rw [add_assoc]
  have h2 : ∀ x : ℝ, K * ∫ s in (i : ℝ)..i + x, ∫ ω, f (s / n) ω ∂μ = ∫ s in ((K * i : ℤ) : ℝ)..((K * i : ℤ) : ℝ) + K * x, ∫ ω, f (s / (K * n : ℕ)) ω ∂μ := fun x => by
    have := intervalIntegral.integral_comp_mul_left (a := (i : ℝ)) (b := i + x) (fun s => ∫ ω, f (s / (K * n : ℕ)) ω ∂μ) hK'.ne'
    rw [smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hK'.ne'] at this
    push_cast at this ⊢
    rw [← mul_add, ← this]
    congr 1
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [mul_div_mul_left _ _ hK'.ne']
  have part := hF.part ((K * i + s : ℤ) : ℝ) hδ
  rw [← dig_eq μ (f := f) (K * n)] at part
  have split := intervalIntegral.integral_add_adjacent_intervals (hF.ii ((K * i : ℤ) : ℝ) (((K * i : ℤ) : ℝ) + s)) (hF.ii (((K * i : ℤ) : ℝ) + s) (((K * i : ℤ) : ℝ) + s + δ))
  have x1 : K * exc μ n f i g = (∑ t ∈ range s, a (K * i + t)) + (∫ x in ((K * i + s : ℤ) : ℝ)..((K * i + s : ℤ) : ℝ) + δ, ∫ ω, f (x / (K * n : ℕ)) ω ∂μ) - g * ∑ t ∈ range K, a (K * i + t) := by
    unfold exc
    rw [mul_sub, h2, e, sums, sums, dig_eq, show K * (g * ∫ s in (i : ℝ)..i + 1, ∫ ω, f (s / n) ω ∂μ) = g * (K * ∫ s in (i : ℝ)..i + 1, ∫ ω, f (s / n) ω ∂μ) by ring, h2 1, mul_one,
      ← add_assoc, ← split, show ((K * i + s : ℤ) : ℝ) = ((K * i : ℤ) : ℝ) + s by push_cast; ring]
  have c1 : c (s + 1) = c s + (K * a (K * i + s) - ∑ t ∈ range K, a (K * i + t)) := by
    simp only [c]; rw [sum_range_succ]; push_cast; ring
  rw [c1, x1]
  have e2 : K * ((∑ t ∈ range s, a (K * i + t)) + (∫ x in ((K * i + s : ℤ) : ℝ)..((K * i + s : ℤ) : ℝ) + δ, ∫ ω, f (x / (K * n : ℕ)) ω ∂μ) - g * ∑ t ∈ range K, a (K * i + t)) -
      ((1 - δ) * c s + δ * (c s + (K * a (K * i + s) - ∑ t ∈ range K, a (K * i + t)))) = K * ((∫ x in ((K * i + s : ℤ) : ℝ)..((K * i + s : ℤ) : ℝ) + δ, ∫ ω, f (x / (K * n : ℕ)) ω ∂μ) - δ * a (K * i + s)) := by
    simp only [c]; linear_combination (-∑ t ∈ range K, a (K * i + t)) * e
  rw [e2, abs_mul, abs_of_pos hK']
  exact mul_le_mul_of_nonneg_left part hK'.le
end
end SigmaFifteen.Pr
