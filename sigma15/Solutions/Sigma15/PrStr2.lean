import Solutions.Sigma15.PrStr1
/-!
# The compiled checker for pairs: strings of the bound from finer tiles, the integer test
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Pr
open MeasureTheory SigmaFourteen Finset Tile

/-- what the string `F` says about the digits `a` on `N` tiles at the position `p` -/
structure Fine (N : ℕ) (T : ℤ) (F : Fs) (p : ℝ) (a E ρ : ℤ → ℝ) : Prop where
  per : ∀ j, E (j + N) = E j
  eq : ∀ j, T * a j = lp p (zi N F.m0 j) (zi N F.m1 j) + (E j - E (j - 1)) + ρ j
  bE : ∀ j, |E j| ≤ zi N F.dl j
  bρ : ∀ j, |ρ j| ≤ zi N F.rs j

theorem iabsR (x : ℤ) : ((iabs x : ℤ) : ℝ) = |(x : ℝ)| := by unfold iabs; rw [Int.natCast_natAbs, Int.cast_abs]
theorem lp_abs {p x y z c : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hx : |x - z| ≤ c) (hy : |y - z| ≤ c) : |lp p x y - z| ≤ c := by
  have := abs_comb_le hp hx hy
  rwa [show (1 - p) * (x - z) + p * (y - z) = lp p x y - z by unfold lp; ring] at this
theorem lp_abs0 {p x y c : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hx : |x| ≤ c) (hy : |y| ≤ c) : |lp p x y| ≤ c := abs_comb_le hp hx hy
theorem abs3 {a b c : ℝ} : |a + b + c| ≤ |a| + |b| + |c| := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)

section
variable {n K : ℕ} {T : ℤ} {F : Fs} {p : ℝ} {a E ρ : ℤ → ℝ}

theorem Fine.sum {N : ℕ} (H : Fine N T F p a E ρ) (J : ℤ) (s : ℕ) : ∑ t ∈ range s, T * a (J + t) =
    lp p (∑ t ∈ range s, (zi N F.m0 (J + t) : ℝ)) (∑ t ∈ range s, (zi N F.m1 (J + t) : ℝ)) + (E (J + s - 1) - E (J - 1)) + ∑ t ∈ range s, ρ (J + t) := by
  induction s with
  | zero => simp [lp]
  | succ s ih =>
    rw [sum_range_succ, ih, H.eq, sum_range_succ, sum_range_succ, sum_range_succ, show J + ((s + 1 : ℕ) : ℤ) - 1 = J + s by push_cast; ring]
    unfold lp; ring

/-- the sums over `K` fine tiles -/
def sz (N K : ℕ) (a : Array ℤ) (J : ℤ) : ℤ := ∑ t ∈ range K, zi N a (J + t)
theorem sm_eq {N : ℕ} (hN : 0 < N) (K : ℕ) (a : Array ℤ) {m : ℕ} {J : ℤ} (h : (m : ℤ) ≡ J [ZMOD N]) (s : ℕ) : sumLt s (fun t => gi a ((m + t) % N)) = ∑ t ∈ range s, zi N a (J + t) := by
  rw [sumLt_eq]
  exact sum_congr rfl fun t _ => zz hN a (by push_cast; exact h.add_right _)
variable (F T) in
theorem x_ok {N : ℕ} (hN : 0 < N) (hK : 0 < K) (J : ℤ) : zi N (F.x N K T).m0 J = sz N K F.m0 J ∧ zi N (F.x N K T).m1 J = sz N K F.m1 J ∧ zi N (F.x N K T).r J = sz N K F.rs J ∧
    zi N (F.x N K T).e J = zi N F.dl (J - 1) + zi N F.dl (J + K - 1) + sz N K F.rs J ∧
    zi N (F.x N K T).v J = min (T / 4 + 1) (q4 T 0 (zi N F.m0 J) (zi N F.m1 J) (zi N F.m0 J) (zi N F.m1 J) 0 0 0 0 (zi N F.dl (J - 1) + zi N F.dl J + zi N F.rs J) 0 / (4 * 1048576 * T) + 1) := by
  have h := pl_mod hN J
  have h0 : ((pl N J + (N - 1) : ℕ) : ℤ) ≡ J - 1 [ZMOD N] := by
    rw [Nat.cast_add, Nat.cast_sub hN, show J - 1 = J + (0 - 1) by ring, show ((pl N J : ℕ) : ℤ) + ((N : ℤ) - ((1 : ℕ) : ℤ)) = pl N J + (N + (0 - 1)) by push_cast; ring]
    exact h.add (by simp [Int.ModEq])
  have h1 : ((pl N J + (K - 1) : ℕ) : ℤ) ≡ J + K - 1 [ZMOD N] := by
    rw [Nat.cast_add, Nat.cast_sub hK, show J + K - 1 = J + ((K : ℤ) - ((1 : ℕ) : ℤ)) by push_cast; ring]
    exact h.add_right _
  have r : ∀ a : Array ℤ, sm N K a (pl N J) = sz N K a J := fun a => sm_eq hN K a h K
  have g : ∀ a : Array ℤ, gi a (pl N J) = zi N a J := fun a => rfl
  have t : ∀ f, gi (tab N f) (pl N J) = f (pl N J) := fun f => tab_lt _ _ (pl_lt hN J)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> unfold Fs.x <;> dsimp only <;> rw [zi_tab hN]
  · exact r _
  · exact r _
  · exact r _
  · rw [t, r, zz hN _ h0, zz hN _ h1]
  · rw [zz hN _ h0]; rfl

section
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {f : ℝ → Ω → ℝ} (hn : 0 < n) (hK : 0 < K) (hT : 0 < T) (hf : Ind f) (hp : p ∈ Set.Icc (0 : ℝ) 1)
  (H : Fine (K * n) T F p (fun j => dig μ (K * n) f j) E ρ)
include hn hK hT hf hp H

theorem rest_ok (J : ℤ) {s : ℕ} (hs : s ≤ K) : |∑ t ∈ range s, ρ (J + t)| ≤ (sz (K * n) K F.rs J : ℝ) := by
  have h0 : ∀ j, (0 : ℝ) ≤ zi (K * n) F.rs j := fun j => (abs_nonneg _).trans (H.bρ j)
  unfold sz; push_cast
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun t _ => H.bρ _).trans (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hs) fun t _ _ => h0 _))
/-- tiles at multiples of fine tiles -/
theorem tile_eq (J : ℤ) : (K * T : ℝ) * dig μ n f (J / K) = lp p (sz (K * n) K F.m0 J) (sz (K * n) K F.m1 J) + (E (J + K - 1) - E (J - 1)) + ∑ t ∈ range K, ρ (J + t) := by
  have hK' : (0 : ℝ) < K := by positivity
  have h1 := (dig_part μ hn hK hf J (δ := 0) ⟨le_rfl, zero_le_one⟩).2
  rw [h1]
  have h2 := H.sum J K
  rw [← mul_sum] at h2
  unfold sz
  push_cast at h2 ⊢
  rw [← h2]; field_simp
theorem tile_err (J : ℤ) : |(K * T : ℝ) * dig μ n f (J / K) - lp p (sz (K * n) K F.m0 J) (sz (K * n) K F.m1 J)| ≤ zi (K * n) (F.x (K * n) K T).e J := by
  rw [tile_eq μ hn hK hT hf hp H, (x_ok T F (by positivity) hK J).2.2.2.1]
  have h1 := H.bE (J + K - 1); have h2 := H.bE (J - 1); have h3 := rest_ok μ hn hK hT hf hp H J le_rfl
  push_cast
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
theorem v_ok (J : ℤ) : T * (dig μ (K * n) f J * (1 - dig μ (K * n) f J)) ≤ zi (K * n) (F.x (K * n) K T).v J := by
  rw [(x_ok T F (by positivity) hK J).2.2.2.2]
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have e := H.eq J
  set a := dig μ (K * n) f J
  set X := q4 T 0 (zi (K * n) F.m0 J) (zi (K * n) F.m1 J) (zi (K * n) F.m0 J) (zi (K * n) F.m1 J) 0 0 0 0 (zi (K * n) F.dl (J - 1) + zi (K * n) F.dl J + zi (K * n) F.rs J) 0 with hX
  have h1 := H.bE J; have h2 := H.bE (J - 1); have h3 := H.bρ J
  have q : (4 * (T * (1048576 * (T * a) + (0 : ℤ) * (0 : ℤ) * 0) - (1024 * (T * a) + (0 : ℤ) * 0) ^ 2) : ℝ) ≤ X := by
    refine q4_ok (d := T * a) (e := 0) le_rfl (w1 := 1 - p) (w2 := p) (w3 := 0) (w4 := 0) (by linarith [hp.2]) hp.1 le_rfl le_rfl (by ring) ?_ (by simp)
    rw [e]
    push_cast
    unfold lp
    rw [abs_le] at *
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have q' : T * (a * (1 - a)) * (4 * 1048576 * T) ≤ X := by refine le_trans (le_of_eq ?_) q; push_cast; ring
  rw [Int.cast_min]
  refine le_min ?_ ?_
  · have h : T < 4 * (T / 4 + 1) := by omega
    have h' : (T : ℝ) < 4 * ((T / 4 + 1 : ℤ) : ℝ) := by exact_mod_cast h
    have : a * (1 - a) ≤ 1 / 4 := by nlinarith [sq_nonneg (a - 1 / 2)]
    nlinarith
  · have hm : 0 < 4 * 1048576 * T := by positivity
    have h : X < (X / (4 * 1048576 * T) + 1) * (4 * 1048576 * T) := Int.lt_mul_of_ediv_lt hm (by omega)
    have h' : (X : ℝ) < ((X / (4 * 1048576 * T) + 1 : ℤ) : ℝ) * (4 * 1048576 * T) := by exact_mod_cast h
    exact le_of_mul_le_mul_right (q'.trans h'.le) (by positivity)
/-- turned tiles -/
theorem turn_err (J : ℤ) {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1) : |(K * T : ℝ) * dig μ n f ((J + δ) / K) - ((1 - δ) * lp p (sz (K * n) K F.m0 J) (sz (K * n) K F.m1 J) + δ * lp p (sz (K * n) K F.m0 (J + 1)) (sz (K * n) K F.m1 (J + 1)))| ≤
    max (zi (K * n) (F.x (K * n) K T).e J) (zi (K * n) (F.x (K * n) K T).e (J + 1)) + zi (K * n) (F.x (K * n) K T).v J + zi (K * n) (F.x (K * n) K T).v (J + K) := by
  have hK' : (0 : ℝ) < K := by positivity
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have h1 := (dig_part μ hn hK hf J hδ).1
  have v1 := v_ok μ hn hK hT hf hp H J; have v2 := v_ok μ hn hK hT hf hp H (J + K)
  have t1 := tile_err μ hn hK hT hf hp H J; have t2 := tile_err μ hn hK hT hf hp H (J + 1)
  push_cast at v2 t2
  have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ K * T by positivity)
  rw [← abs_of_nonneg (show (0 : ℝ) ≤ K * T by positivity), ← abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ K * T by positivity)] at h2
  have h3 := abs_comb_le hδ (t1.trans (le_max_left _ ((zi (K * n) (F.x (K * n) K T).e (J + 1) : ℤ) : ℝ))) (t2.trans (le_max_right _ _))
  have e : (K * T : ℝ) * dig μ n f ((J + δ) / K) - ((1 - δ) * lp p (sz (K * n) K F.m0 J) (sz (K * n) K F.m1 J) + δ * lp p (sz (K * n) K F.m0 (J + 1)) (sz (K * n) K F.m1 (J + 1))) =
      (K * T) * (dig μ n f ((J + δ) / K) - ((1 - δ) * dig μ n f (J / K) + δ * dig μ n f ((J + 1) / K))) +
      ((1 - δ) * ((K * T) * dig μ n f (J / K) - lp p (sz (K * n) K F.m0 J) (sz (K * n) K F.m1 J)) + δ * ((K * T) * dig μ n f ((J + 1) / K) - lp p (sz (K * n) K F.m0 (J + 1)) (sz (K * n) K F.m1 (J + 1)))) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have h4 : (K * T : ℝ) * ((dig μ (K * n) f J * (1 - dig μ (K * n) f J) + dig μ (K * n) f (J + K) * (1 - dig μ (K * n) f (J + K))) / K) =
      T * (dig μ (K * n) f J * (1 - dig μ (K * n) f J)) + T * (dig μ (K * n) f (J + K) * (1 - dig μ (K * n) f (J + K))) := by field_simp
  rw [h4] at h2
  push_cast
  linarith
/-- `ec`: the nodes -/
theorem cS_err (J : ℤ) {s : ℕ} (hs : s ≤ K) : let N := K * n; let c := fun a => (K : ℝ) * (∑ t ∈ range s, (zi N a (J + t) : ℝ)) - s * ∑ t ∈ range K, (zi N a (J + t) : ℝ)
    |T * (K * (∑ t ∈ range s, dig μ (K * n) f ((J + t : ℤ) : ℝ)) - s * ∑ t ∈ range K, dig μ (K * n) f ((J + t : ℤ) : ℝ)) - lp p (c F.m0) (c F.m1)| ≤
      if s = 0 ∨ s = K then 0 else K * zi N F.dl (J + s - 1) + (K - s) * zi N F.dl (J - 1) + s * zi N F.dl (J + K - 1) + K * sz N K F.rs J := by
  intro N c
  have a1 := H.sum J s; have a2 := H.sum J K
  rw [← mul_sum] at a1 a2
  have hs' : (s : ℝ) ≤ K := by exact_mod_cast hs
  have e : T * (K * (∑ t ∈ range s, dig μ (K * n) f ((J + t : ℤ) : ℝ)) - s * ∑ t ∈ range K, dig μ (K * n) f ((J + t : ℤ) : ℝ)) - lp p (c F.m0) (c F.m1) =
      K * E (J + s - 1) - (K - s) * E (J - 1) - s * E (J + K - 1) + (K * ∑ t ∈ range s, ρ (J + t) - s * ∑ t ∈ range K, ρ (J + t)) := by
    simp only [c, lp] at a1 a2 ⊢
    linear_combination (K : ℝ) * a1 - (s : ℝ) * a2
  rw [e]
  split_ifs with h
  · rcases h with rfl | rfl <;> simp
  · have bE : ∀ j, |E j| ≤ zi N F.dl j := H.bE
    have b1 := mul_le_mul_of_nonneg_left (bE (J + s - 1)) (Nat.cast_nonneg (α := ℝ) K)
    have b2 := mul_le_mul_of_nonneg_left (bE (J - 1)) (sub_nonneg.2 hs')
    have b3 := mul_le_mul_of_nonneg_left (bE (J + K - 1)) (Nat.cast_nonneg (α := ℝ) s)
    have b4 : |K * ∑ t ∈ range s, ρ (J + t) - s * ∑ t ∈ range K, ρ (J + t)| ≤ K * (sz N K F.rs J : ℝ) := by
      have sp : ∑ t ∈ range K, ρ (J + t) = ∑ t ∈ range s, ρ (J + t) + ∑ t ∈ Finset.Ico s K, ρ (J + t) := (sum_range_add_sum_Ico _ hs).symm
      have sr : ∑ t ∈ range K, (zi N F.rs (J + t) : ℝ) = ∑ t ∈ range s, (zi N F.rs (J + t) : ℝ) + ∑ t ∈ Finset.Ico s K, (zi N F.rs (J + t) : ℝ) := (sum_range_add_sum_Ico _ hs).symm
      have r1 := (abs_sum_le_sum_abs (fun t : ℕ => ρ (J + t)) (range s)).trans (sum_le_sum fun t _ => H.bρ _)
      have r2 := (abs_sum_le_sum_abs (fun t : ℕ => ρ (J + t)) (Finset.Ico s K)).trans (sum_le_sum fun t _ => H.bρ _)
      unfold sz; push_cast
      rw [sp, sr]
      have q1 := mul_le_mul_of_nonneg_left r1 (sub_nonneg.2 hs'); have q2 := mul_le_mul_of_nonneg_left r2 (Nat.cast_nonneg (α := ℝ) s)
      have z1 : 0 ≤ ∑ t ∈ range s, (zi N F.rs (J + t) : ℝ) := (abs_nonneg _).trans r1
      have z2 : 0 ≤ ∑ t ∈ Finset.Ico s K, (zi N F.rs (J + t) : ℝ) := (abs_nonneg _).trans r2
      have y1 := mul_nonneg (Nat.cast_nonneg (α := ℝ) s) z1; have y2 := mul_nonneg (sub_nonneg.2 hs') z2
      rw [show ∀ x y : ℝ, K * x - s * (x + y) = (K - s) * x + (-s) * y from fun x y => by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hs'), abs_neg, Nat.abs_cast]
      linarith
    rw [show ∀ x y z w : ℝ, x - y - z + w = x + (-y) + (-z) + w from fun x y z w => by ring]
    refine (abs_add_le _ _).trans ((add_le_add (abs3 (a := K * E (J + s - 1))) b4).trans ?_)
    rw [abs_neg, abs_neg, abs_mul, abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast, abs_of_nonneg (sub_nonneg.2 hs')]
    push_cast
    linarith
end
end
end SigmaFifteen.Pr
