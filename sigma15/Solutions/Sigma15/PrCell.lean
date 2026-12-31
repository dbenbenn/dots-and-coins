import Solutions.Sigma15.PrTile
import Solutions.Sigma15.Cell
/-!
# The changed pair bound: one bin, all bins

Coefficients `c` are any numbers: what they miss of the coefficient of the rule costs `2 max (c - K) 0` (products are between `0` and `1`); so positive products can be dropped at will.
Covariances: `c a a' = A t ^ (a + a') + rest`; the part with `A ≥ 0` is `A cov (D + t N, D' + t N')`.
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen
open MeasureTheory SigmaFourteen Finset Tile

/-- standard deviations of `D + t N` on tiles (`s`) and on turned tiles (`st`) -/
structure Tile.EHolds {Ω : Type*} [MeasurableSpace Ω] (J : Set ℝ) (μ : Measure Ω) (n : ℕ) (f : Fin 2 → ℝ → ℝ → Ω → ℝ) (t : ℝ) (s st : ℤ → ℝ) : Prop where
  s_dig : ∀ p ∈ J, ∀ i : ℤ, √(varE t (dig μ n (f 0 p) i) (dig μ n (f 1 p) i)) ≤ s i
  st_dig : ∀ p ∈ J, ∀ i : ℤ, ∀ g ∈ Set.Icc (0 : ℝ) 1, √(varE t (dig μ n (f 0 p) (i + g)) (dig μ n (f 1 p) (i + g))) ≤ st i

/-- one product, one sense of rotation, without the covariance -/
def prod2 (n : ℕ) (X Y : St2) (c p p' : ℝ) (k : ℤ) (g : ℝ) : ℝ :=
  -(c * (ang (main2 n X Y p p') k g + mid2 n X Y p k)) + |c| * (ang (lin2 n X Y) k g + turn2 n X Y k)
/-- one bin, one sense of rotation -/
def bin2 (n : ℕ) (X Y : Fin 2 → St2) (sX sY : ℤ → ℝ) (c v : Fin 2 → Fin 2 → ℝ) (A p p' : ℝ) (k : ℤ) (g : ℝ) : ℝ :=
  ∑ a, ∑ a', (prod2 n (X a) (Y a') (c a a') p p' k g + v a a' * dcor n (X a).w (Y a').wt k) + A * dcor n sX sY k

section bin
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} {f h : Fin 2 → ℝ → ℝ → Ω → ℝ} {X Y : Fin 2 → St2} {J J' : Set ℝ}
  {c v : Fin 2 → Fin 2 → ℝ} {A t : ℝ} {sX sX' sY' sY : ℤ → ℝ}

/-- One bin, one sense of rotation. Strings are needed for the products with `c ≠ 0` or `v ≠ 0` only. -/
theorem bin_side (hn : 0 < n) (hf : ∀ p ∈ J, Disj (f 0 p) (f 1 p)) (hh : ∀ p ∈ J', Disj (h 0 p) (h 1 p))
    (hc : ∀ a a', c a a' ≠ 0 ∨ v a a' ≠ 0 → (X a).Holds J μ n (f a) ∧ (Y a').Holds J' μ n (h a')) (hA : 0 ≤ A) (hv : ∀ a a' : Fin 2, |c a a' - A * t ^ (a.val + a'.val)| ≤ v a a')
    (hE : A ≠ 0 → EHolds J μ n f t sX sX' ∧ EHolds J' μ n h t sY' sY)
    {p p' g : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp' : p' ∈ Set.Icc (0 : ℝ) 1) (hJ : p ∈ J) (hJ' : p' ∈ J') (hg : g ∈ Set.Icc (0 : ℝ) 1) (k : ℤ) :
    -(∑ a, ∑ a', c a a' * cor μ (f a p) (h a' p') ((k + g) / n)) ≤ bin2 n X Y sX sY c v A p p' k g := by
  have hn' : (0 : ℝ) < n := by positivity
  have If : ∀ a, Ind (f a p) := fun a => by fin_cases a; exacts [(hf p hJ).iD, (hf p hJ).iN]
  have Ih : ∀ a, Ind (h a p') := fun a => by fin_cases a; exacts [(hh p' hJ').iD, (hh p' hJ').iN]
  -- the digits
  have dp : ∀ a a', -(c a a' * ((∑ i ∈ range n, dig μ n (f a p) i * dig μ n (h a' p') ((i + k : ℤ) + g)) / n)) ≤ prod2 n (X a) (Y a') (c a a') p p' k g := by
    intro a a'
    by_cases h0 : c a a' = 0
    · simp [prod2, h0]
    obtain ⟨HX, HY⟩ := hc a a' (.inl h0)
    have h1 := mul_le_mul_of_nonneg_left (turned2 μ hn HX HY hp hp' hJ hJ' hg k) (abs_nonneg (c a a'))
    rw [← abs_mul] at h1
    have h2 := (neg_abs_le _).trans' (neg_le_neg h1)
    unfold prod2 ang
    linarith
  -- the covariances, tile by tile
  have cp : ∀ i ∈ range n, -(∑ a, ∑ a', c a a' * cv μ n (f a p) (h a' p') k g i) ≤ ∑ a, ∑ a', v a a' * ((X a).w i * (Y a').wt (i + k)) + A * (sX i * sY (i + k)) := by
    intro i _
    have h1 : -(A * (cv μ n (f 0 p) (h 0 p') k g i + t * (cv μ n (f 0 p) (h 1 p') k g i + cv μ n (f 1 p) (h 0 p') k g i) + t ^ 2 * cv μ n (f 1 p) (h 1 p') k g i)) ≤ A * (sX i * sY (i + k)) := by
      by_cases h0 : A = 0
      · simp [h0]
      obtain ⟨EX, EY⟩ := hE h0
      have e1 := cvE_abs μ (n := n) (hf p hJ) (hh p' hJ') t g k i
      have w1 : √(varE t (dig μ n (f 0 p) (i : ℝ)) (dig μ n (f 1 p) (i : ℝ))) ≤ sX i := by have := EX.s_dig p hJ i; push_cast at this; exact this
      have w2 := EY.st_dig p' hJ' (i + k) g hg
      have e2 := e1.trans (mul_le_mul w1 w2 (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans w1))
      have e3 := mul_le_mul_of_nonneg_left ((neg_le_of_abs_le e2)) hA
      linarith
    have h2 : ∀ a a' : Fin 2, -((c a a' - A * t ^ (a.val + a'.val)) * cv μ n (f a p) (h a' p') k g i) ≤ v a a' * ((X a).w i * (Y a').wt (i + k)) := by
      intro a a'
      have q0 := cv_abs μ (n := n) (If a) (Ih a') g k i
      by_cases h0 : v a a' = 0
      · have : c a a' - A * t ^ (a.val + a'.val) = 0 := abs_nonpos_iff.1 (h0 ▸ hv a a')
        rw [this, h0]; simp
      obtain ⟨HX, HY⟩ := hc a a' (.inr h0)
      have w1 : cw (dig μ n (f a p) (i : ℝ)) ≤ (X a).w i := by have := HX.w_dig p hJ i; push_cast at this; exact this
      have w2 := HY.wt_dig p' hJ' (i + k) g hg
      have q1 := q0.trans (mul_le_mul w1 w2 (cw_nonneg _) ((cw_nonneg _).trans w1))
      have q2 := mul_le_mul (hv a a') q1 (abs_nonneg _) ((abs_nonneg _).trans (hv a a'))
      rw [← abs_mul] at q2
      exact (neg_le_abs _).trans q2
    have a00 := h2 0 0; have a01 := h2 0 1; have a10 := h2 1 0; have a11 := h2 1 1
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, add_zero, zero_add, pow_zero, pow_one, one_add_one_eq_two] at a00 a01 a10 a11 ⊢
    linarith
  have cs := div_le_div_of_nonneg_right (Finset.sum_le_sum cp) hn'.le
  have e1 : (∑ i ∈ range n, -(∑ a, ∑ a', c a a' * cv μ n (f a p) (h a' p') k g i)) / n = -∑ a, ∑ a', c a a' * ((∑ i ∈ range n, cv μ n (f a p) (h a' p') k g i) / n) := by
    simp only [Fin.sum_univ_two, Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have e2 : (∑ i ∈ range n, (∑ a, ∑ a', v a a' * ((X a).w i * (Y a').wt (i + k)) + A * (sX i * sY (i + k)))) / n = ∑ a, ∑ a', v a a' * dcor n (X a).w (Y a').wt k + A * dcor n sX sY k := by
    simp only [Fin.sum_univ_two, Finset.sum_add_distrib, ← Finset.mul_sum, dcor]; ring
  rw [e1, e2] at cs
  have d00 := dp 0 0; have d01 := dp 0 1; have d10 := dp 1 0; have d11 := dp 1 1
  simp only [cor_tm μ hn (If _) (Ih _), bin2]
  simp only [Fin.sum_univ_two] at cs ⊢
  linarith

theorem cor_mem {u w : ℝ → Ω → ℝ} (hu : Ind u) (hw : Ind w) (θ : ℝ) : 0 ≤ cor μ u w θ ∧ cor μ u w θ ≤ 1 := by
  have := ((hu.bd.mul (hw.bd.comp (c := fun t => t + θ) (by fun_prop))).av μ).int_mem zero_le_one
  simpa [cor] using this

/-- **One bin**, both senses of rotation, any coefficients `c` in place of `K`. -/
theorem bin_two (hn : 0 < n) (hf : ∀ p ∈ J, Disj (f 0 p) (f 1 p)) (hh : ∀ p ∈ J', Disj (h 0 p) (h 1 p))
    (hc : ∀ a a', c a a' ≠ 0 ∨ v a a' ≠ 0 → (X a).Holds J μ n (f a) ∧ (Y a').Holds J' μ n (h a')) (hA : 0 ≤ A) (hv : ∀ a a' : Fin 2, |c a a' - A * t ^ (a.val + a'.val)| ≤ v a a')
    (hE : A ≠ 0 → EHolds J μ n f t sX sX' ∧ EHolds J' μ n h t sY' sY)
    {p p' g : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp' : p' ∈ Set.Icc (0 : ℝ) 1) (hJ : p ∈ J) (hJ' : p' ∈ J') (hg : g ∈ Set.Icc (0 : ℝ) 1) (k : ℤ) (K : Fin 2 → Fin 2 → ℝ) :
    -(∑ a, ∑ a', K a a' * (cor μ (f a p) (h a' p') ((k + g) / n) + cor μ (f a p) (h a' p') (-((k + g) / n)))) ≤
      bin2 n X Y sX sY c v A p p' k g + bin2 n X Y sX sY c v A p p' (-k - 1) (1 - g) + ∑ a, ∑ a', 2 * max (c a a' - K a a') 0 := by
  have If : ∀ a, Ind (f a p) := fun a => by fin_cases a; exacts [(hf p hJ).iD, (hf p hJ).iN]
  have Ih : ∀ a, Ind (h a p') := fun a => by fin_cases a; exacts [(hh p' hJ').iD, (hh p' hJ').iN]
  have h1 := bin_side μ hn hf hh hc hA hv hE hp hp' hJ hJ' hg k
  have h2 := bin_side μ hn hf hh hc hA hv hE hp hp' hJ hJ' (g := 1 - g) ⟨by linarith [hg.2], by linarith [hg.1]⟩ (-k - 1)
  rw [show (((-k - 1 : ℤ) : ℝ) + (1 - g)) / n = -((k + g) / n) by push_cast; ring] at h2
  have m : ∀ a a' θ, (c a a' - K a a') * cor μ (f a p) (h a' p') θ ≤ max (c a a' - K a a') 0 := fun a a' θ => by
    obtain ⟨q0, q1⟩ := cor_mem μ (If a) (Ih a') θ
    exact (mul_le_mul_of_nonneg_right (le_max_left _ 0) q0).trans (mul_le_of_le_one_right (le_max_right _ _) q1)
  simp only [Fin.sum_univ_two] at h1 h2 ⊢
  linarith [m 0 0 ((k + g) / n), m 0 1 ((k + g) / n), m 1 0 ((k + g) / n), m 1 1 ((k + g) / n), m 0 0 (-((k + g) / n)), m 0 1 (-((k + g) / n)), m 1 0 (-((k + g) / n)), m 1 1 (-((k + g) / n))]
end bin

/-! ### All bins -/
theorem disj_fam {R : Set PQ} (hR : MeasurableSet R) (h1 : ∀ y ∈ R, 1 ≤ nsq y) (r : ℝ) : Disj (fam R 0 r) (fam R 1 r) := by
  have key : ∀ t y, y ∈ R → (fM (circ r (2 * Real.pi * t)) y = 0 ∨ fM (circ r (2 * Real.pi * t)) y = 1) ∧ (fN (circ r (2 * Real.pi * t)) y = 0 ∨ fN (circ r (2 * Real.pi * t)) y = 1) ∧
      fN (circ r (2 * Real.pi * t)) y ≤ fM (circ r (2 * Real.pi * t)) y := by
    intro t y hy
    refine ⟨by unfold fM; split_ifs <;> simp, by unfold fN; split_ifs <;> simp, ?_⟩
    have := (fDN_mem (a := 0) (x := circ r (2 * Real.pi * t)) (h1 y hy)).1
    simpa [fDN] using this
  refine ⟨ind_fam hR h1 0 r, ind_fam hR h1 1 r, fun t y => ?_, fun t y => ?_, fun t y => ?_⟩ <;> by_cases hy : y ∈ R
  all_goals simp only [fam, Set.indicator, hy, if_true, if_false, mul_zero, fDN, one_ne_zero]
  all_goals
    obtain ⟨a | a, b | b, c⟩ := key t y hy <;> simp only [a, b] at c ⊢ <;> first | (norm_num; done) | (exfalso; linarith)

/-- **The pair term** on a pair of cells of distances and a cell of angles; `w i` stands for `6 vol (R i)`. -/
theorem pair_cell2 {ι : Type*} {L : ℕ} {b : ℕ → ℝ} {I : Finset ι} {R : ι → Set PQ} {lb : ι → ℕ} (H : Bins L b I R lb) (hb : ∀ l, 0 < b l) (q : ℕ → Quad) {n : ℕ} (hn : 0 < n)
    {r₀ r₁ s₀ s₁ : ℝ} {X Y : ι → Fin 2 → St2} {sX sX' sY' sY : ι → ℤ → ℝ} {c v : ι → Fin 2 → Fin 2 → ℝ} {A t : ι → ℝ}
    (hc : ∀ i ∈ I, volume (R i) ≠ 0 → ∀ a a', c i a a' ≠ 0 ∨ v i a a' ≠ 0 → (X i a).Holds (pos r₀ r₁) (nu (R i)) n (fun p => fam (R i) a ((1 - p) * r₀ + p * r₁)) ∧
      (Y i a').Holds (pos s₀ s₁) (nu (R i)) n (fun p => fam (R i) a' ((1 - p) * s₀ + p * s₁)))
    (hA : ∀ i ∈ I, 0 ≤ A i) (hv : ∀ i ∈ I, ∀ a a' : Fin 2, |c i a a' - A i * t i ^ (a.val + a'.val)| ≤ v i a a')
    (hE : ∀ i ∈ I, volume (R i) ≠ 0 → A i ≠ 0 → EHolds (pos r₀ r₁) (nu (R i)) n (fun a p => fam (R i) a ((1 - p) * r₀ + p * r₁)) (t i) (sX i) (sX' i) ∧
      EHolds (pos s₀ s₁) (nu (R i)) n (fun a p => fam (R i) a ((1 - p) * s₀ + p * s₁)) (t i) (sY' i) (sY i))
    {p p' g : ℝ} (hp : p ∈ pos r₀ r₁) (hp' : p' ∈ pos s₀ s₁) (hg : g ∈ Set.Icc (0 : ℝ) 1) (k : ℤ) (B : ℝ)
    (hB : ∑ i ∈ I with volume (R i) ≠ 0, (bin2 n (X i) (Y i) (sX i) (sY i) (c i) (v i) (A i) p p' k g + bin2 n (X i) (Y i) (sX i) (sY i) (c i) (v i) (A i) p p' (-k - 1) (1 - g) +
      ∑ a, ∑ a', 2 * max (c i a a' - 6 * volume.real (R i) * (q (lb i)).K a a') 0) ≤ B) :
    -Vterm L b q ((1 - p) * r₀ + p * r₁) ((1 - p') * s₀ + p' * s₁) (2 * Real.pi * ((k + g) / n)) ≤ B := by
  refine le_trans ?_ hB
  rw [Vterm_eq H hb, ← sum_neg_distrib, sum_filter]
  refine sum_le_sum fun i hi => ?_
  by_cases h0 : volume (R i) = 0
  · simp [Measure.real, h0]
  rw [if_pos h0]
  have : IsProbabilityMeasure (nu (R i)) := ProbabilityTheory.cond_isProbabilityMeasure_of_finite h0 (H.fin hi)
  have := bin_two (nu (R i)) (f := fun a p => fam (R i) a ((1 - p) * r₀ + p * r₁)) (h := fun a p => fam (R i) a ((1 - p) * s₀ + p * s₁)) hn
    (fun p _ => disj_fam (H.meas i hi) (H.lo i hi) _) (fun p _ => disj_fam (H.meas i hi) (H.lo i hi) _) (hc i hi h0) (hA i hi) (hv i hi) (hE i hi h0) hp.1 hp'.1 hp hp' hg k
    (fun a a' => 6 * volume.real (R i) * (q (lb i)).K a a')
  refine le_trans (le_of_eq ?_) this
  simp only [Fin.sum_univ_two]; ring

/-- **The cap**: no products of strings, only means of the first partner. -/
theorem pair_cap {ι : Type*} {L : ℕ} {b : ℕ → ℝ} {I : Finset ι} {R : ι → Set PQ} {lb : ι → ℕ} (H : Bins L b I R lb) (hb : ∀ l, 0 < b l) (q : ℕ → Quad) (r s θ : ℝ) :
    -Vterm L b q r s (2 * Real.pi * θ) ≤ ∑ i ∈ I with volume (R i) ≠ 0, 6 * volume.real (R i) * ∑ a, ∑ a', 2 * (max (-(q (lb i)).K a a') 0 * ∫ t in (0 : ℝ)..1, ∫ y, fam (R i) a r t y ∂nu (R i)) := by
  rw [Vterm_eq H hb, ← sum_neg_distrib, sum_filter]
  refine sum_le_sum fun i hi => ?_
  by_cases h0 : volume (R i) = 0
  · simp [Measure.real, h0]
  rw [if_pos h0, ← mul_neg]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have : IsProbabilityMeasure (nu (R i)) := ProbabilityTheory.cond_isProbabilityMeasure_of_finite h0 (H.fin hi)
  have hI : ∀ a r, Ind (fam (R i) a r) := fun a r => ind_fam (H.meas i hi) (H.lo i hi) a r
  have m : ∀ a a' θ, cor (nu (R i)) (fam (R i) a r) (fam (R i) a' s) θ ≤ ∫ t in (0 : ℝ)..1, ∫ y, fam (R i) a r t y ∂nu (R i) := fun a a' θ => by
    have h2 := (hI a' s).bd.comp (c := fun t => t + θ) (by fun_prop)
    refine intervalIntegral.integral_mono_on zero_le_one ((((hI a r).bd.mul h2).av _).ii _ _) (((hI a r).bd.av _).ii _ _) fun t _ => ?_
    exact integral_mono (((hI a r).bd.mul h2).inner _ t) ((hI a r).bd.inner _ t) fun y => mul_le_of_le_one_right ((hI a r).nonneg _ _) ((hI a' s).le_one _ _)
  have key : ∀ a a', -((q (lb i)).K a a' * (cor (nu (R i)) (fam (R i) a r) (fam (R i) a' s) θ + cor (nu (R i)) (fam (R i) a r) (fam (R i) a' s) (-θ))) ≤
      2 * (max (-(q (lb i)).K a a') 0 * ∫ t in (0 : ℝ)..1, ∫ y, fam (R i) a r t y ∂nu (R i)) := fun a a' => by
    have c0 := (cor_mem (nu (R i)) (hI a r) (hI a' s) θ).1; have c1 := (cor_mem (nu (R i)) (hI a r) (hI a' s) (-θ)).1
    have s1 := add_le_add (m a a' θ) (m a a' (-θ))
    have t1 := mul_le_mul_of_nonneg_right (le_max_left (-(q (lb i)).K a a') 0) (add_nonneg c0 c1)
    have t2 := mul_le_mul_of_nonneg_left s1 (le_max_right (-(q (lb i)).K a a') 0)
    linarith
  simp only [Fin.sum_univ_two] at key ⊢
  linarith [key 0 0, key 0 1, key 1 0, key 1 1]
end SigmaFifteen
