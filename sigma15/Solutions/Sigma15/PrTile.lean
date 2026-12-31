import Solutions.Sigma15.Tile
/-!
# The changed pair bound, tiles (`box/RESUME.md`, 6, with the repairs of 28 December)

First partner `X`: `m0 m1 dl rs up st w`. Second partner `Y`: `m0 m1 dl rs`, the middle `ec` and half width `eh` of the range of `e(δ)` (the part over `[0, δ]` of a tile, minus `δ` times the digit),
`u` (nodes and steps of `ec`), `g` (steps of the nodes and second differences of `ec`), `wt`. The nodes may be negative or above 1.
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Tile
open MeasureTheory Finset

variable {Ω : Type*} [MeasurableSpace Ω]

/-- the part over `[x, x + g]` of a tile, minus `g` times its digit -/
def exc (μ : Measure Ω) (n : ℕ) (f : ℝ → Ω → ℝ) (x g : ℝ) : ℝ := (∫ s in x..x + g, ∫ ω, f (s / n) ω ∂μ) - g * dig μ n f x

/-- the strings of a partner for the changed bound -/
structure St2 where
  (m0 m1 dl rs up st ec eh u g w wt : ℤ → ℝ)

structure St2.Holds (J : Set ℝ) (μ : Measure Ω) (n : ℕ) (f : ℝ → ℝ → Ω → ℝ) (X : St2) : Prop where
  ind : ∀ p ∈ J, Ind (f p)
  per : ∀ i, X.m0 (i + n) = X.m0 i ∧ X.m1 (i + n) = X.m1 i ∧ X.dl (i + n) = X.dl i ∧ X.st (i + n) = X.st i ∧ X.ec (i + n) = X.ec i ∧ X.eh (i + n) = X.eh i
  dec : ∀ p ∈ J, Dec n (fun i => dig μ n (f p) i) (fun i => (1 - p) * X.m0 i + p * X.m1 i) X.dl X.rs
  up_dig : ∀ p ∈ J, ∀ i : ℤ, dig μ n (f p) i ≤ X.up i
  st_dig : ∀ p ∈ J, ∀ i : ℤ, |dig μ n (f p) (i + 1 : ℤ) - dig μ n (f p) i| ≤ X.st i
  e_dig : ∀ p ∈ J, ∀ i : ℤ, ∀ g ∈ Set.Icc (0 : ℝ) 1, |exc μ n (f p) i g - X.ec i| ≤ X.eh i
  /-- the steps of `ec` on both sides: they belong to a cell of angles, the products are interpolated -/
  u_node : ∀ i, (|X.m0 i| + |X.ec (i + 1) - X.ec i| ≤ X.u i ∧ |X.m0 i| + |X.ec i - X.ec (i - 1)| ≤ X.u i) ∧
    (|X.m1 i| + |X.ec (i + 1) - X.ec i| ≤ X.u i ∧ |X.m1 i| + |X.ec i - X.ec (i - 1)| ≤ X.u i)
  g_node : ∀ i, (|X.m0 (i + 1) - X.m0 i| + |X.ec (i + 2) - 2 * X.ec (i + 1) + X.ec i| ≤ X.g i ∧ |X.m0 (i + 1) - X.m0 i| + |X.ec (i + 1) - 2 * X.ec i + X.ec (i - 1)| ≤ X.g i) ∧
    (|X.m1 (i + 1) - X.m1 i| + |X.ec (i + 2) - 2 * X.ec (i + 1) + X.ec i| ≤ X.g i ∧ |X.m1 (i + 1) - X.m1 i| + |X.ec (i + 1) - 2 * X.ec i + X.ec (i - 1)| ≤ X.g i)
  w_dig : ∀ p ∈ J, ∀ i : ℤ, cw (dig μ n (f p) i) ≤ X.w i
  wt_dig : ∀ p ∈ J, ∀ i : ℤ, ∀ g ∈ Set.Icc (0 : ℝ) 1, cw (dig μ n (f p) (i + g)) ≤ X.wt i

/-- the main part, bilinear in the distances -/
def main2 (n : ℕ) (X Y : St2) (p p' : ℝ) (k : ℤ) : ℝ :=
  (1 - p) * (1 - p') * dcor n X.m0 Y.m0 k + (1 - p) * p' * dcor n X.m0 Y.m1 k + p * (1 - p') * dcor n X.m1 Y.m0 k + p * p' * dcor n X.m1 Y.m1 k
/-- losses that are interpolated in the angle -/
def lin2 (n : ℕ) (X Y : St2) (k : ℤ) : ℝ := dcor n X.dl Y.g k + dcor n X.st Y.dl k + dcor n X.rs Y.u k + dcor n X.up Y.rs k
/-- the steps of `ec` -/
def dec' (Y : St2) (i : ℤ) : ℝ := Y.ec (i + 1) - Y.ec i
/-- the part of the main term that belongs to the cell of angles -/
def mid2 (n : ℕ) (X Y : St2) (p : ℝ) (k : ℤ) : ℝ := (1 - p) * dcor n X.m0 (dec' Y) k + p * dcor n X.m1 (dec' Y) k
/-- the losses that belong to the cell of angles: turned tiles -/
def turn2 (n : ℕ) (X Y : St2) (k : ℤ) : ℝ := dcor n X.st (fun i => Y.eh (i + 1)) k

section
variable (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem exc_per {n : ℕ} (hn : 0 < n) {f : ℝ → Ω → ℝ} (hf : Ind f) (x g : ℝ) : exc μ n f (x + n) g = exc μ n f x g := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  unfold exc
  have h1 := intervalIntegral.integral_comp_add_right (a := x) (b := x + g) (fun s => ∫ ω, f (s / n) ω ∂μ) (n : ℝ)
  have h2 : ∀ s : ℝ, (s + n) / n = s / n + 1 := fun s => by field_simp
  simp only [h2, hf.per] at h1
  rw [dig_per μ hn hf, h1, add_right_comm]

/-- a turned tile from the digits and `exc` -/
theorem dig_exc {n : ℕ} {f : ℝ → Ω → ℝ} (hf : Ind f) (x : ℝ) (g : ℝ) :
    dig μ n f (x + g) = (1 - g) * dig μ n f x + g * dig μ n f (x + 1) + (exc μ n f (x + 1) g - exc μ n f x g) := by
  have hF : Bd1 (fun s => ∫ ω, f (s / n) ω ∂μ) := (hf.bd.comp (c := fun s => s / n) (by fun_prop)).av μ
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hF.ii x (x + g)) (hF.ii (x + g) (x + g + 1))
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hF.ii x (x + 1)) (hF.ii (x + 1) (x + g + 1))
  have h3 : x + 1 + g = x + g + 1 := by ring
  have d1 := dig_eq μ (f := f) n (x + g)
  have d2 := dig_eq μ (f := f) n x
  unfold exc
  rw [h3]
  linear_combination d1 - d2 + h1 - h2

theorem ang_comb {g x y c d : ℝ} (hg : g ∈ Set.Icc (0 : ℝ) 1) (hx : x ≤ c) (hy : y ≤ d) : (1 - g) * x + g * y ≤ (1 - g) * c + g * d :=
  add_le_add (mul_le_mul_of_nonneg_left hx (by linarith [hg.2])) (mul_le_mul_of_nonneg_left hy hg.1)
/-- `|(1 - g) ((1 - p) x0 + p x1) + g ((1 - p) y0 + p y1) + z|` -/
theorem abs_comb2 {g p x0 x1 y0 y1 z c d : ℝ} (hg : g ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) (h0 : |x0| + |z| ≤ c) (h1 : |x1| + |z| ≤ c) (h2 : |y0| + |z| ≤ d) (h3 : |y1| + |z| ≤ d) :
    |(1 - g) * ((1 - p) * x0 + p * x1) + g * ((1 - p) * y0 + p * y1) + z| ≤ (1 - g) * c + g * d := by
  have a := abs_comb_le hp (show |x0| ≤ c - |z| by linarith) (show |x1| ≤ c - |z| by linarith)
  have b := abs_comb_le hp (show |y0| ≤ d - |z| by linarith) (show |y1| ≤ d - |z| by linarith)
  have q := ang_comb hg a b
  have t1 := abs_add_le ((1 - g) * ((1 - p) * x0 + p * x1) + g * ((1 - p) * y0 + p * y1)) z
  have t2 := abs_add_le ((1 - g) * ((1 - p) * x0 + p * x1)) (g * ((1 - p) * y0 + p * y1))
  rw [abs_mul, abs_mul, abs_of_nonneg hg.1, abs_of_nonneg (show 0 ≤ 1 - g by linarith [hg.2])] at t2
  linarith

/-- **Digits of turned tiles against the main part.** -/
theorem turned2 {n : ℕ} (hn : 0 < n) {f h : ℝ → ℝ → Ω → ℝ} {X Y : St2} {J J' : Set ℝ} (hX : X.Holds J μ n f) (hY : Y.Holds J' μ n h)
    {p p' g : ℝ} (_hp : p ∈ Set.Icc (0 : ℝ) 1) (hp' : p' ∈ Set.Icc (0 : ℝ) 1) (hJ : p ∈ J) (hJ' : p' ∈ J') (hg : g ∈ Set.Icc (0 : ℝ) 1) (k : ℤ) :
    |(∑ i ∈ range n, dig μ n (f p) i * dig μ n (h p') ((i + k : ℤ) + g)) / n - ((1 - g) * main2 n X Y p p' k + g * main2 n X Y p p' (k + 1) + mid2 n X Y p k)| ≤
      (1 - g) * lin2 n X Y k + g * lin2 n X Y (k + 1) + turn2 n X Y k := by
  have hn' : (0 : ℝ) < n := by positivity
  obtain ⟨E, ρ, pE, hE⟩ := hY.dec p' hJ'
  have pm := fun i => hY.per i
  set B : ℤ → ℝ := fun i => (1 - g) * ((1 - p') * Y.m0 i + p' * Y.m1 i) + g * ((1 - p') * Y.m0 (i + 1) + p' * Y.m1 (i + 1)) + dec' Y i with hB
  set η : ℤ → ℝ := fun i => exc μ n (h p') i g - Y.ec i with hη
  have eh : ∀ i, |η i| ≤ Y.eh i := fun i => hY.e_dig p' hJ' i g hg
  have ad : ∀ i : ℤ, i + (n : ℤ) + 1 = i + 1 + n := fun i => by ring
  have pη : ∀ i, η (i + n) = η i := fun i => by
    have := exc_per μ hn (hY.ind p' hJ') (i : ℝ) g
    simp only [hη, (pm i).2.2.2.2.1]; push_cast; rw [this]
  have d' : Dec n (fun i : ℤ => dig μ n (h p') (i + g)) B (fun i => (1 - g) * Y.dl i + g * Y.dl (i + 1) + Y.eh (i + 1)) (fun i => (1 - g) * Y.rs i + g * Y.rs (i + 1)) := by
    refine ⟨fun i => (1 - g) * E i + g * E (i + 1) + η (i + 1), fun i => (1 - g) * ρ i + g * ρ (i + 1), fun i => ?_, fun i => ⟨?_, ?_, ?_⟩⟩
    · simp only [ad, pE, pη]
    · have h1 := dig_exc μ (n := n) (hY.ind p' hJ') (i : ℝ) g
      have h2 := (hE i).1
      have h3 := (hE (i + 1)).1
      simp only [add_sub_cancel_right, sub_add_cancel] at h3 ⊢
      push_cast at h3
      simp only [hB, hη, dec']
      push_cast
      linear_combination h1 + (1 - g) * h2 + g * h3
    · refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) (eh _))
      rw [abs_mul, abs_mul, abs_of_nonneg hg.1, abs_of_nonneg (show 0 ≤ 1 - g by linarith [hg.2])]
      exact ang_comb hg (hE i).2.1 (hE (i + 1)).2.1
    · refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hg.1, abs_of_nonneg (show 0 ≤ 1 - g by linarith [hg.2])]
      exact ang_comb hg (hE i).2.2 (hE (i + 1)).2.2
  have key := sum_dec (n := n) k (hX.dec p hJ) d' (up := X.up) (gr := X.st) (up' := fun i => (1 - g) * Y.u i + g * Y.u (i + 1)) (gr0' := fun i => (1 - g) * Y.g i + g * Y.g (i + 1))
    (fun i => by have := dig_per μ hn (hX.ind p hJ) i; push_cast; exact this)
    (fun i => by simp only [hB, dec', ad, (pm _).1, (pm _).2.1, (pm _).2.2.2.2.1])
    (fun i => by rw [abs_of_nonneg (dig_mem μ (hX.ind p hJ) i).1]; exact hX.up_dig p hJ i)
    (fun i => by
      have a := hY.u_node i; have b := hY.u_node (i + 1)
      simp only [add_sub_cancel_right] at b
      exact abs_comb2 hg hp' a.1.1 a.2.1 b.1.2 b.2.2)
    (fun i => by have := hX.st_dig p hJ i; exact this)
    (fun i => by
      have a := hY.g_node i; have b := hY.g_node (i + 1)
      simp only [add_sub_cancel_right] at b
      have e2 : i + 1 + 1 = i + 2 := by ring
      have := abs_comb2 hg hp' a.1.1 a.2.1 (by simpa only [e2] using b.1.2) (by simpa only [e2] using b.2.2)
      refine le_of_eq_of_le ?_ this
      simp only [hB, dec', e2]
      congr 1; ring)
  have e1 : (1 - g) * main2 n X Y p p' k + g * main2 n X Y p p' (k + 1) + mid2 n X Y p k = (∑ i ∈ range n, ((1 - p) * X.m0 i + p * X.m1 i) * B (i + k)) / n := by
    simp only [main2, mid2, dcor, mul_div_assoc', ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hB, ← add_assoc]
    ring
  have e2 : (1 - g) * lin2 n X Y k + g * lin2 n X Y (k + 1) + turn2 n X Y k =
      (∑ i ∈ range n, X.dl i * ((1 - g) * Y.g (i + k) + g * Y.g (i + k + 1)) + ∑ i ∈ range n, X.st i * ((1 - g) * Y.dl (i + k) + g * Y.dl (i + k + 1) + Y.eh (i + k + 1)) +
        ∑ i ∈ range n, X.rs i * ((1 - g) * Y.u (i + k) + g * Y.u (i + k + 1)) + ∑ i ∈ range n, X.up i * ((1 - g) * Y.rs (i + k) + g * Y.rs (i + k + 1))) / n := by
    simp only [lin2, turn2, dcor, mul_div_assoc', ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [← add_assoc]
    ring
  rw [e1, e2, ← sub_div, abs_div, abs_of_pos hn']
  exact div_le_div_of_nonneg_right key hn'.le

/-! ### Covariances -/
/-- the mean of the product on the tile `i`, second partner turned by `k + g` tiles -/
def tm (n : ℕ) (f h : ℝ → Ω → ℝ) (k : ℤ) (g : ℝ) (i : ℕ) : ℝ := ∫ τ in (0 : ℝ)..1, ∫ ω, f ((i + τ) / n) ω * h (((i + k : ℤ) + g + τ) / n) ω ∂μ
/-- its covariance -/
def cv (n : ℕ) (f h : ℝ → Ω → ℝ) (k : ℤ) (g : ℝ) (i : ℕ) : ℝ := tm μ n f h k g i - dig μ n f i * dig μ n h ((i + k : ℤ) + g)

theorem cor_tm {n : ℕ} (hn : 0 < n) {f h : ℝ → Ω → ℝ} (hf : Ind f) (hh : Ind h) (g : ℝ) (k : ℤ) :
    cor μ f h ((k + g) / n) = (∑ i ∈ range n, dig μ n f i * dig μ n h ((i + k : ℤ) + g)) / n + (∑ i ∈ range n, cv μ n f h k g i) / n := by
  have hc : Bd (fun t ω => f t ω * h (t + (k + g) / n) ω) := hf.bd.mul (hh.bd.comp (c := fun t => t + (k + g) / n) (by fun_prop))
  rw [← add_div, ← Finset.sum_add_distrib]
  refine ((hc.av μ).split hn).trans ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : ∀ τ : ℝ, ((i : ℝ) + τ) / n + (k + g) / n = ((i + k : ℤ) + g + τ) / n := fun τ => by
    push_cast; rw [← add_div]; congr 1; ring
  simp only [cv, tm, e]
  ring

theorem cv_abs {n : ℕ} {f h : ℝ → Ω → ℝ} (hf : Ind f) (hh : Ind h) (g : ℝ) (k : ℤ) (i : ℕ) :
    |cv μ n f h k g i| ≤ cw (dig μ n f i) * cw (dig μ n h ((i + k : ℤ) + g)) := by
  have := Bd.prod_mem μ (hf.bd.comp (c := fun τ => ((i : ℝ) + τ) / n) (by fun_prop)) (hh.bd.comp (c := fun τ => ((i + k : ℤ) + g + τ) / n) (by fun_prop))
  obtain ⟨h0, h1, h2, h3⟩ : 0 ≤ tm μ n f h k g i ∧ tm μ n f h k g i ≤ dig μ n f i ∧ tm μ n f h k g i ≤ dig μ n h ((i + k : ℤ) + g) ∧ dig μ n f i + dig μ n h ((i + k : ℤ) + g) - 1 ≤ tm μ n f h k g i := this
  have da := dig_mem μ (n := n) hf i
  have db := dig_mem μ (n := n) hh ((i + k : ℤ) + g)
  have q1 := prod_le _ _ _ da.1 da.2 db.1 db.2 h1 h2
  have q2 := (le_prod _ _ _ da.1 da.2 db.1 db.2 h0 h3).1
  unfold cv
  rw [abs_le]
  constructor <;> linarith

/-- Cauchy-Schwarz from the nonnegative quadratic form -/
theorem cs_form {A B C a b : ℝ} (h : ∀ x y z : ℝ, 0 ≤ x ^ 2 * A + y ^ 2 * B + z ^ 2 + 2 * x * y * C + 2 * x * z * a + 2 * y * z * b) :
    |C - a * b| ≤ √(A - a ^ 2) * √(B - b ^ 2) := by
  have h' : ∀ x y : ℝ, 0 ≤ (A - a ^ 2) * (x * x) + 2 * y * (C - a * b) * x + y ^ 2 * (B - b ^ 2) := fun x y => by
    have := h x y (-(x * a + y * b)); nlinarith
  have hA : 0 ≤ A - a ^ 2 := by have := h' 1 0; linarith
  have d := discrim_le_zero fun x => (show 0 ≤ (A - a ^ 2) * (x * x) + (2 * 1 * (C - a * b)) * x + (B - b ^ 2) by have := h' x 1; linarith)
  rw [← Real.sqrt_mul hA]
  refine Real.abs_le_sqrt ?_
  unfold discrim at d; nlinarith

theorem int_lin {m : ℕ} {φ : Fin m → ℝ → Ω → ℝ} (hφ : ∀ j, Bd (φ j)) (c : Fin m → ℝ) :
    ∫ t in (0 : ℝ)..1, ∫ ω, ∑ j, c j * φ j t ω ∂μ = ∑ j, c j * ∫ t in (0 : ℝ)..1, ∫ ω, φ j t ω ∂μ := by
  have e : ∀ t, ∫ ω, ∑ j, c j * φ j t ω ∂μ = ∑ j, c j * ∫ ω, φ j t ω ∂μ := fun t => by
    rw [integral_finsetSum _ fun j _ => ((hφ j).inner μ t).const_mul _]
    simp only [integral_const_mul]
  simp only [e]
  rw [intervalIntegral.integral_finsetSum fun j _ => (((hφ j).av μ).ii _ _).const_mul _]
  simp only [intervalIntegral.integral_const_mul]

/-- the variance of `D + t N` on a tile, from the digits `d`, `e` of `D`, `N` -/
def varE (t d e : ℝ) : ℝ := d + t ^ 2 * e - (d + t * e) ^ 2

/-- `D`, `N` are indicators of disjoint sets -/
structure Disj (D N : ℝ → Ω → ℝ) : Prop where
  iD : Ind D
  iN : Ind N
  sqD : ∀ t ω, D t ω * D t ω = D t ω
  sqN : ∀ t ω, N t ω * N t ω = N t ω
  mul : ∀ t ω, D t ω * N t ω = 0

/-- **The covariance of `D + t N`**: Cauchy-Schwarz with the true variances. -/
theorem cvE_abs {n : ℕ} {D N D' N' : ℝ → Ω → ℝ} (H : Disj D N) (H' : Disj D' N') (t g : ℝ) (k : ℤ) (i : ℕ) :
    |cv μ n D D' k g i + t * (cv μ n D N' k g i + cv μ n N D' k g i) + t ^ 2 * cv μ n N N' k g i| ≤
      √(varE t (dig μ n D i) (dig μ n N i)) * √(varE t (dig μ n D' ((i + k : ℤ) + g)) (dig μ n N' ((i + k : ℤ) + g))) := by
  have c1 : ∀ {f : ℝ → Ω → ℝ}, Ind f → Bd fun τ => f ((i + τ) / n) := fun hf => hf.bd.comp (c := fun τ => ((i : ℝ) + τ) / n) (by fun_prop)
  have c2 : ∀ {f : ℝ → Ω → ℝ}, Ind f → Bd fun τ => f (((i + k : ℤ) + g + τ) / n) := fun hf => hf.bd.comp (c := fun τ => ((i + k : ℤ) + g + τ) / n) (by fun_prop)
  have key := cs_form (A := dig μ n D i + t ^ 2 * dig μ n N i) (B := dig μ n D' ((i + k : ℤ) + g) + t ^ 2 * dig μ n N' ((i + k : ℤ) + g))
    (C := tm μ n D D' k g i + t * (tm μ n D N' k g i + tm μ n N D' k g i) + t ^ 2 * tm μ n N N' k g i) (a := dig μ n D i + t * dig μ n N i)
    (b := dig μ n D' ((i + k : ℤ) + g) + t * dig μ n N' ((i + k : ℤ) + g)) (fun x y z => by
      have h1 : Bd (fun (_ : ℝ) (_ : Ω) => (1 : ℝ)) := ⟨measurable_const, fun _ _ => zero_le_one, fun _ _ => le_rfl⟩
      have L := int_lin μ (φ := ![fun τ => D ((i + τ) / n), fun τ => N ((i + τ) / n), fun τ => D' (((i + k : ℤ) + g + τ) / n), fun τ => N' (((i + k : ℤ) + g + τ) / n),
          fun τ ω => D ((i + τ) / n) ω * D' (((i + k : ℤ) + g + τ) / n) ω, fun τ ω => D ((i + τ) / n) ω * N' (((i + k : ℤ) + g + τ) / n) ω,
          fun τ ω => N ((i + τ) / n) ω * D' (((i + k : ℤ) + g + τ) / n) ω, fun τ ω => N ((i + τ) / n) ω * N' (((i + k : ℤ) + g + τ) / n) ω, fun _ _ => 1])
        (fun j => by
          fin_cases j
          exacts [c1 H.iD, c1 H.iN, c2 H'.iD, c2 H'.iN, (c1 H.iD).mul (c2 H'.iD), (c1 H.iD).mul (c2 H'.iN), (c1 H.iN).mul (c2 H'.iD), (c1 H.iN).mul (c2 H'.iN), h1])
        ![x ^ 2 + 2 * x * z, x ^ 2 * t ^ 2 + 2 * x * z * t, y ^ 2 + 2 * y * z, y ^ 2 * t ^ 2 + 2 * y * z * t, 2 * x * y, 2 * x * y * t, 2 * x * y * t, 2 * x * y * t ^ 2, z ^ 2]
      have pos : 0 ≤ ∫ τ in (0 : ℝ)..1, ∫ ω, (x * (D ((i + τ) / n) ω + t * N ((i + τ) / n) ω) + y * (D' (((i + k : ℤ) + g + τ) / n) ω + t * N' (((i + k : ℤ) + g + τ) / n) ω) + z) ^ 2 ∂μ :=
        intervalIntegral.integral_nonneg zero_le_one fun τ _ => integral_nonneg fun ω => sq_nonneg _
      have e : ∀ τ ω, (x * (D ((i + τ) / n) ω + t * N ((i + τ) / n) ω) + y * (D' (((i + k : ℤ) + g + τ) / n) ω + t * N' (((i + k : ℤ) + g + τ) / n) ω) + z) ^ 2 =
          ∑ j, ![x ^ 2 + 2 * x * z, x ^ 2 * t ^ 2 + 2 * x * z * t, y ^ 2 + 2 * y * z, y ^ 2 * t ^ 2 + 2 * y * z * t, 2 * x * y, 2 * x * y * t, 2 * x * y * t, 2 * x * y * t ^ 2, z ^ 2] j *
            ![fun τ => D ((i + τ) / n), fun τ => N ((i + τ) / n), fun τ => D' (((i + k : ℤ) + g + τ) / n), fun τ => N' (((i + k : ℤ) + g + τ) / n),
          fun τ ω => D ((i + τ) / n) ω * D' (((i + k : ℤ) + g + τ) / n) ω, fun τ ω => D ((i + τ) / n) ω * N' (((i + k : ℤ) + g + τ) / n) ω,
          fun τ ω => N ((i + τ) / n) ω * D' (((i + k : ℤ) + g + τ) / n) ω, fun τ ω => N ((i + τ) / n) ω * N' (((i + k : ℤ) + g + τ) / n) ω, fun _ _ => 1] j τ ω := fun τ ω => by
        have a1 := H.sqD ((i + τ) / n) ω; have a2 := H.sqN ((i + τ) / n) ω; have a3 := H.mul ((i + τ) / n) ω
        have b1 := H'.sqD (((i + k : ℤ) + g + τ) / n) ω; have b2 := H'.sqN (((i + k : ℤ) + g + τ) / n) ω; have b3 := H'.mul (((i + k : ℤ) + g + τ) / n) ω
        simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.sum_univ_zero, Matrix.cons_val_fin_one]
        linear_combination x ^ 2 * a1 + x ^ 2 * t ^ 2 * a2 + 2 * x ^ 2 * t * a3 + y ^ 2 * b1 + y ^ 2 * t ^ 2 * b2 + 2 * y ^ 2 * t * b3
      simp only [e] at pos
      rw [L] at pos
      simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.sum_univ_zero, Matrix.cons_val_fin_one] at pos
      have o : (∫ τ in (0 : ℝ)..1, ∫ ω : Ω, (1 : ℝ) ∂μ) = 1 := by simp
      rw [o] at pos
      refine pos.trans (le_of_eq ?_)
      simp only [tm, dig]
      ring)
  refine le_of_eq_of_le ?_ (key.trans (le_of_eq ?_))
  · congr 1; unfold cv; ring
  · rfl
end
end SigmaFifteen.Tile
