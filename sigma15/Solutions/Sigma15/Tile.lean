import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
/-!
# Part B: tiles

The circle is `ℝ / ℤ`, cut into `n` cells; `Ω` with the probability measure `μ` is a set of directions and levels. No geometry.
`f p t ω` is the indicator of a partner whose distance is `(1 - p) r₀ + p r₁`, at the angle `t`.
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Tile
open MeasureTheory Finset

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A measurable function of angle and `ω` with values in `[0, 1]`, of period `1` in the angle. -/
structure Ind (f : ℝ → Ω → ℝ) : Prop where
  meas : Measurable (Function.uncurry f)
  nonneg : ∀ t ω, 0 ≤ f t ω
  le_one : ∀ t ω, f t ω ≤ 1
  per : ∀ t ω, f (t + 1) ω = f t ω

/-- The digit: the mean of `f` over the tile `[x / n, (x + 1) / n] × Ω` (`x` real: turned tiles are included). -/
def dig (μ : Measure Ω) (n : ℕ) (f : ℝ → Ω → ℝ) (x : ℝ) : ℝ := ∫ τ in (0 : ℝ)..1, ∫ ω, f ((x + τ) / n) ω ∂μ

/-- The mean of `f(t) h(t + θ)`. -/
def cor (μ : Measure Ω) (f h : ℝ → Ω → ℝ) (θ : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, ∫ ω, f t ω * h (t + θ) ω ∂μ

/-- The product of two strings of digits at the shift `k`. -/
def dcor (n : ℕ) (x y : ℤ → ℝ) (k : ℤ) : ℝ := (∑ i ∈ range n, x i * y (i + k)) / n

/-- covariance factor, both signs -/
def cw (a : ℝ) : ℝ := √(a * (1 - a))
/-- covariance factor of the lower bound -/
def cw3 (a : ℝ) : ℝ := a ^ (3 / 4 : ℝ) * (1 - a) ^ (1 / 4 : ℝ)

/-- `a = A + (difference of partial sums at most dl) + (rest at most rs)`. -/
def Dec (n : ℕ) (a A dl rs : ℤ → ℝ) : Prop :=
  ∃ E ρ : ℤ → ℝ, (∀ i, E (i + n) = E i) ∧ ∀ i, a i = A i + (E i - E (i - 1)) + ρ i ∧ |E i| ≤ dl i ∧ |ρ i| ≤ rs i

/-- The strings of a partner on a cell of distances (`pair.py`: `m0 m1 dl rs up gr gr0 va w w3`; `wt`, `w3t`: suprema over turned tiles). -/
structure Str where
  (m0 m1 dl rs up gr gr0 va w w3 wt w3t : ℤ → ℝ)

/-- What the strings of a family `f p` have to satisfy, for the positions `p ∈ J ⊆ [0, 1]` in the cell of distances (`J` leaves out the distance `0`). -/
structure Str.Holds (J : Set ℝ) (μ : Measure Ω) (n : ℕ) (f : ℝ → ℝ → Ω → ℝ) (X : Str) : Prop where
  ind : ∀ p ∈ J, Ind (f p)
  per : ∀ i, X.m0 (i + n) = X.m0 i ∧ X.m1 (i + n) = X.m1 i ∧ X.dl (i + n) = X.dl i ∧ X.rs (i + n) = X.rs i ∧
    X.up (i + n) = X.up i ∧ X.gr (i + n) = X.gr i ∧ X.gr0 (i + n) = X.gr0 i ∧ X.va (i + n) = X.va i ∧
    X.wt (i + n) = X.wt i ∧ X.w3t (i + n) = X.w3t i
  /-- between the ends of the cell of distances -/
  dec : ∀ p ∈ J, Dec n (fun i => dig μ n (f p) i) (fun i => (1 - p) * X.m0 i + p * X.m1 i) X.dl X.rs
  up_dig : ∀ p ∈ J, ∀ i : ℤ, dig μ n (f p) i ≤ X.up i
  up_node : ∀ i, |X.m0 i| ≤ X.up i ∧ |X.m1 i| ≤ X.up i
  /-- differences in both directions -/
  gr_dig : ∀ p ∈ J, ∀ i : ℤ, |dig μ n (f p) (i + 1 : ℤ) - dig μ n (f p) i| ≤ X.gr i ∧
    |dig μ n (f p) (i + 1 : ℤ) - dig μ n (f p) i| ≤ X.gr (i + 1)
  gr0_node : ∀ i, |X.m0 (i + 1) - X.m0 i| ≤ X.gr0 i ∧ |X.m1 (i + 1) - X.m1 i| ≤ X.gr0 i
  va_dig : ∀ p ∈ J, ∀ i : ℤ, dig μ n (f p) i * (1 - dig μ n (f p) i) ≤ X.va i
  w_dig : ∀ p ∈ J, ∀ i : ℤ, cw (dig μ n (f p) i) ≤ X.w i ∧ cw3 (dig μ n (f p) i) ≤ X.w3 i
  /-- all tiles between `i` and `i + 1` -/
  wt_dig : ∀ p ∈ J, ∀ (i : ℤ), ∀ g ∈ Set.Icc (0 : ℝ) 1,
    cw (dig μ n (f p) (i + g)) ≤ X.wt i ∧ cw3 (dig μ n (f p) (i + g)) ≤ X.w3t i

/-- The bilinear main part at a multiple of the cell. -/
def main (n : ℕ) (X Y : Str) (p p' : ℝ) (k : ℤ) : ℝ :=
  (1 - p) * (1 - p') * dcor n X.m0 Y.m0 k + (1 - p) * p' * dcor n X.m0 Y.m1 k +
    p * (1 - p') * dcor n X.m1 Y.m0 k + p * p' * dcor n X.m1 Y.m1 k

/-- The losses that may be interpolated in the angle: distances, rests, angles between multiples of the cell. -/
def lin (n : ℕ) (X Y : Str) (k : ℤ) : ℝ :=
  dcor n X.dl Y.gr0 k + dcor n X.gr Y.dl k + dcor n X.rs Y.up k + dcor n X.up Y.rs k + dcor n X.gr Y.va k

/-! ### Helpers: finite sums of periodic functions -/

theorem sum_shift {n : ℕ} {F : ℤ → ℝ} (hF : ∀ i, F (i + n) = F i) (c : ℤ) :
    ∑ i ∈ range n, F (i + c) = ∑ i ∈ range n, F i := by
  have step : ∀ c : ℤ, ∑ i ∈ range n, F (i + (c + 1)) = ∑ i ∈ range n, F (i + c) := by
    intro c
    have h1 := Finset.sum_range_succ (fun i : ℕ => F (i + c)) n
    have h2 := Finset.sum_range_succ' (fun i : ℕ => F (i + c)) n
    have h3 : F ((n : ℤ) + c) = F (((0 : ℕ) : ℤ) + c) := by
      rw [add_comm, hF]; simp
    have h4 : ∑ i ∈ range n, F (((i + 1 : ℕ) : ℤ) + c) = ∑ i ∈ range n, F (i + (c + 1)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1; push_cast; ring
    rw [← h4]; linarith
  induction c using Int.induction_on with
  | zero => simp
  | succ i ih => rw [step, ih]
  | pred i ih => rw [← ih, ← step]; simp

theorem abs_sum_mul_le {n : ℕ} {x y u v : ℕ → ℝ} (h1 : ∀ i, |x i| ≤ u i) (h2 : ∀ i, |y i| ≤ v i) :
    |∑ i ∈ range n, x i * y i| ≤ ∑ i ∈ range n, u i * v i := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (h1 i) (h2 i) (abs_nonneg _) ((abs_nonneg _).trans (h1 i))

/-- The product of two decomposed strings. -/
theorem sum_dec {n : ℕ} (k : ℤ) {a A b B dl rs dl' rs' up gr up' gr0' : ℤ → ℝ}
    (hd : Dec n a A dl rs) (hd' : Dec n b B dl' rs')
    (pa : ∀ i, a (i + n) = a i) (pB : ∀ i, B (i + n) = B i)
    (ua : ∀ i, |a i| ≤ up i) (uB : ∀ i, |B i| ≤ up' i)
    (ga : ∀ i, |a (i + 1) - a i| ≤ gr i) (gB : ∀ i, |B (i + 1) - B i| ≤ gr0' i) :
    |∑ i ∈ range n, a i * b (i + k) - ∑ i ∈ range n, A i * B (i + k)| ≤
      ∑ i ∈ range n, dl i * gr0' (i + k) + ∑ i ∈ range n, gr i * dl' (i + k) +
        ∑ i ∈ range n, rs i * up' (i + k) + ∑ i ∈ range n, up i * rs' (i + k) := by
  obtain ⟨E, ρ, pE, hE⟩ := hd
  obtain ⟨E', ρ', pE', hE'⟩ := hd'
  have s1 : ∑ i ∈ range n, E (i - 1) * B (i + k) = ∑ i ∈ range n, E i * B (i + k + 1) := by
    have := sum_shift (n := n) (F := fun i => E (i - 1) * B (i + k)) (by
      intro i
      show E (i + n - 1) * B (i + n + k) = _
      rw [show i + (n : ℤ) - 1 = i - 1 + n by ring, show i + (n : ℤ) + k = i + k + n by ring, pE, pB]) 1
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [add_sub_cancel_right]
    congr 2; ring
  have s2 : ∑ i ∈ range n, a i * E' (i + k - 1) = ∑ i ∈ range n, a (i + 1) * E' (i + k) := by
    have := sum_shift (n := n) (F := fun i => a i * E' (i + k - 1)) (by
      intro i
      show a (i + n) * E' (i + n + k - 1) = _
      rw [show i + (n : ℤ) + k - 1 = i + k - 1 + n by ring, pE', pa]) 1
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2; ring
  have b1 := abs_sum_mul_le (n := n) (x := fun i => E i) (y := fun i => B (i + k + 1) - B (i + k))
    (u := fun i => dl i) (v := fun i => gr0' (i + k)) (fun i => (hE i).2.1) (fun i => gB _)
  have b2 := abs_sum_mul_le (n := n) (x := fun i => a (i + 1) - a i) (y := fun i => E' (i + k))
    (u := fun i => gr i) (v := fun i => dl' (i + k)) (fun i => ga _) (fun i => (hE' _).2.1)
  have b3 := abs_sum_mul_le (n := n) (x := fun i => ρ i) (y := fun i => B (i + k))
    (u := fun i => rs i) (v := fun i => up' (i + k)) (fun i => (hE i).2.2) (fun i => uB _)
  have b4 := abs_sum_mul_le (n := n) (x := fun i => a i) (y := fun i => ρ' (i + k))
    (u := fun i => up i) (v := fun i => rs' (i + k)) (fun i => ua _) (fun i => (hE' _).2.2)
  have key : ∑ i ∈ range n, a i * b (i + k) - ∑ i ∈ range n, A i * B (i + k) =
      -(∑ i ∈ range n, E i * (B (i + k + 1) - B (i + k))) - ∑ i ∈ range n, (a (i + 1) - a i) * E' (i + k)
        + ∑ i ∈ range n, ρ i * B (i + k) + ∑ i ∈ range n, a i * ρ' (i + k) := by
    have e1 : ∑ i ∈ range n, a i * b (i + k) - ∑ i ∈ range n, A i * B (i + k) =
        ∑ i ∈ range n, E i * B (i + k) - ∑ i ∈ range n, E (i - 1) * B (i + k) + ∑ i ∈ range n, ρ i * B (i + k)
        + (∑ i ∈ range n, a i * E' (i + k) - ∑ i ∈ range n, a i * E' (i + k - 1)) + ∑ i ∈ range n, a i * ρ' (i + k) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(hE' (i + k)).1]
      linear_combination B (i + k) * (hE i).1
    rw [e1, s1, s2]
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
    ring
  rw [key]
  rw [abs_le] at *
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2]

/-! ### Helpers: integrals -/

/-- Measurable with values in `[0, 1]`. -/
structure Bd (f : ℝ → Ω → ℝ) : Prop where
  meas : Measurable (Function.uncurry f)
  nonneg : ∀ t ω, 0 ≤ f t ω
  le_one : ∀ t ω, f t ω ≤ 1

theorem Ind.bd {f : ℝ → Ω → ℝ} (hf : Ind f) : Bd f := ⟨hf.meas, hf.nonneg, hf.le_one⟩

theorem Bd.comp {f : ℝ → Ω → ℝ} (hf : Bd f) {c : ℝ → ℝ} (hc : Measurable c) : Bd (fun t => f (c t)) :=
  ⟨hf.meas.comp ((hc.comp measurable_fst).prodMk measurable_snd), fun _ _ => hf.nonneg _ _, fun _ _ => hf.le_one _ _⟩

theorem Bd.mul {f h : ℝ → Ω → ℝ} (hf : Bd f) (hh : Bd h) : Bd (fun t ω => f t ω * h t ω) :=
  ⟨hf.meas.mul hh.meas, fun _ _ => mul_nonneg (hf.nonneg _ _) (hh.nonneg _ _),
    fun _ _ => mul_le_one₀ (hf.le_one _ _) (hh.nonneg _ _) (hh.le_one _ _)⟩

/-- Measurable real function with values in `[0, 1]`. -/
structure Bd1 (g : ℝ → ℝ) : Prop where
  meas : Measurable g
  nonneg : ∀ t, 0 ≤ g t
  le_one : ∀ t, g t ≤ 1

theorem Bd1.comp {g : ℝ → ℝ} (hg : Bd1 g) {c : ℝ → ℝ} (hc : Measurable c) : Bd1 (fun t => g (c t)) :=
  ⟨hg.meas.comp hc, fun _ => hg.nonneg _, fun _ => hg.le_one _⟩

theorem Bd1.ii {g : ℝ → ℝ} (hg : Bd1 g) (a b : ℝ) : IntervalIntegrable g volume a b := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun hg.meas.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun t => ?_
  simp only [Real.norm_eq_abs, abs_of_nonneg (hg.nonneg t), abs_one]
  exact hg.le_one t

theorem Bd1.int_mem {g : ℝ → ℝ} (hg : Bd1 g) {a b : ℝ} (hab : a ≤ b) :
    0 ≤ ∫ t in a..b, g t ∧ ∫ t in a..b, g t ≤ b - a := by
  refine ⟨intervalIntegral.integral_nonneg hab fun t _ => hg.nonneg t, ?_⟩
  have := intervalIntegral.integral_mono_on hab (hg.ii a b) (intervalIntegrable_const (c := (1 : ℝ))) fun t _ => hg.le_one t
  simpa using this

/-- The part over `[x, x + g]` of a mean over `[x, x + 1]`. -/
theorem Bd1.part {F : ℝ → ℝ} (hF : Bd1 F) (x : ℝ) {g : ℝ} (hg : g ∈ Set.Icc (0 : ℝ) 1) :
    |(∫ t in x..x + g, F t) - g * ∫ t in x..x + 1, F t| ≤ (∫ t in x..x + 1, F t) * (1 - ∫ t in x..x + 1, F t) := by
  obtain ⟨h0, h1⟩ := hg
  have hs := intervalIntegral.integral_add_adjacent_intervals (hF.ii x (x + g)) (hF.ii (x + g) (x + 1))
  have a1 := hF.int_mem (show x ≤ x + g by linarith)
  have a2 := hF.int_mem (show x + g ≤ x + 1 by linarith)
  rw [← hs]
  generalize (∫ t in x..x + g, F t) = B at *
  generalize (∫ t in x + g..x + 1, F t) = C at *
  have b1 : B ≤ g := by linarith
  have c1 : C ≤ 1 - g := by linarith
  have q : 0 ≤ B * C := mul_nonneg a1.1 a2.1
  have q2 : 0 ≤ (g - B) * (1 - g - C) := mul_nonneg (by linarith) (by linarith)
  rw [abs_le]
  constructor
  · rcases le_total g (1 - (B + C)) with h | h <;> nlinarith [a1.1, a2.1, mul_nonneg (add_nonneg a1.1 a2.1) (sub_nonneg.2 h),
      mul_nonneg (show 0 ≤ 1 - (B + C) by linarith) (sub_nonneg.2 h)]
  · rcases le_total g (B + C) with h | h <;> nlinarith [a1.1, a2.1, mul_nonneg (add_nonneg a1.1 a2.1) (sub_nonneg.2 h),
      mul_nonneg (show 0 ≤ 1 - (B + C) by linarith) (sub_nonneg.2 h)]

theorem Bd1.split {F : ℝ → ℝ} (hF : Bd1 F) {n : ℕ} (hn : 0 < n) :
    ∫ t in (0 : ℝ)..1, F t = (∑ i ∈ range n, ∫ τ in (0 : ℝ)..1, F ((i + τ) / n)) / n := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h1 := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := fun s => F (s / n)) (a := fun i : ℕ => (i : ℝ)) (n := n)
    (fun i _ => (hF.comp (measurable_id.div_const _)).ii _ _)
  have h2 := intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := n) F hn'
  have h3 : ∀ i : ℕ, ∫ τ in (0 : ℝ)..1, F ((i + τ) / n) = ∫ s in (i : ℝ)..(i + 1 : ℕ), F (s / n) := by
    intro i
    have := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := 1) (fun s => F (s / n)) (i : ℝ)
    simpa using this
  simp only [h3, h1]
  rw [Nat.cast_zero, h2, zero_div, div_self hn', smul_eq_mul]
  field_simp

section
variable (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem Bd.inner {f : ℝ → Ω → ℝ} (hf : Bd f) (t : ℝ) : Integrable (f t) μ := by
  refine (integrable_const (1 : ℝ)).mono' (hf.meas.comp measurable_prodMk_left).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun ω => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hf.nonneg t ω)]
  exact hf.le_one t ω

theorem Bd.av {f : ℝ → Ω → ℝ} (hf : Bd f) : Bd1 (fun t => ∫ ω, f t ω ∂μ) := by
  refine ⟨?_, fun t => integral_nonneg fun ω => hf.nonneg t ω, fun t => ?_⟩
  · exact (hf.meas.stronglyMeasurable.integral_prod_right (ν := μ)).measurable
  · have := integral_mono (hf.inner μ t) (integrable_const (1 : ℝ)) fun ω => hf.le_one t ω
    simpa using this

/-- A mean of a product of two functions with values in `[0, 1]`. -/
theorem Bd.prod_mem {f h : ℝ → Ω → ℝ} (hf : Bd f) (hh : Bd h) :
    let a := ∫ t in (0 : ℝ)..1, ∫ ω, f t ω ∂μ
    let b := ∫ t in (0 : ℝ)..1, ∫ ω, h t ω ∂μ
    let m := ∫ t in (0 : ℝ)..1, ∫ ω, f t ω * h t ω ∂μ
    0 ≤ m ∧ m ≤ a ∧ m ≤ b ∧ a + b - 1 ≤ m := by
  intro a b m
  have hm := hf.mul hh
  refine ⟨((hm.av μ).int_mem zero_le_one).1, ?_, ?_, ?_⟩
  · refine intervalIntegral.integral_mono_on zero_le_one ((hm.av μ).ii _ _) ((hf.av μ).ii _ _) fun t _ => ?_
    exact integral_mono (hm.inner μ t) (hf.inner μ t) fun ω => mul_le_of_le_one_right (hf.nonneg _ _) (hh.le_one _ _)
  · refine intervalIntegral.integral_mono_on zero_le_one ((hm.av μ).ii _ _) ((hh.av μ).ii _ _) fun t _ => ?_
    exact integral_mono (hm.inner μ t) (hh.inner μ t) fun ω => mul_le_of_le_one_left (hh.nonneg _ _) (hf.le_one _ _)
  · have e1 : a + b = ∫ t in (0 : ℝ)..1, ((∫ ω, f t ω ∂μ) + ∫ ω, h t ω ∂μ) :=
      (intervalIntegral.integral_add ((hf.av μ).ii _ _) ((hh.av μ).ii _ _)).symm
    have e2 : m + 1 = ∫ t in (0 : ℝ)..1, ((∫ ω, f t ω * h t ω ∂μ) + 1) := by
      rw [intervalIntegral.integral_add ((hm.av μ).ii _ _) intervalIntegrable_const]; simp [m]
    have : a + b ≤ m + 1 := by
      rw [e1, e2]
      refine intervalIntegral.integral_mono_on zero_le_one (((hf.av μ).ii _ _).add ((hh.av μ).ii _ _))
        (((hm.av μ).ii _ _).add intervalIntegrable_const) fun t _ => ?_
      have i1 : (∫ ω, f t ω ∂μ) + ∫ ω, h t ω ∂μ = ∫ ω, (f t ω + h t ω) ∂μ := (integral_add (hf.inner μ t) (hh.inner μ t)).symm
      have i2 : (∫ ω, f t ω * h t ω ∂μ) + 1 = ∫ ω, (f t ω * h t ω + 1) ∂μ := by
        rw [integral_add (hm.inner μ t) (integrable_const _)]; simp
      rw [i1, i2]
      refine integral_mono ((hf.inner μ t).add (hh.inner μ t)) ((hm.inner μ t).add (integrable_const _)) fun ω => ?_
      show f t ω + h t ω ≤ f t ω * h t ω + 1
      nlinarith [hf.le_one t ω, hh.le_one t ω]
    linarith

theorem dig_eq {f : ℝ → Ω → ℝ} (n : ℕ) (x : ℝ) :
    dig μ n f x = ∫ s in x..x + 1, ∫ ω, f (s / n) ω ∂μ := by
  have := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := 1) (fun s => ∫ ω, f (s / n) ω ∂μ) x
  simpa [dig] using this

theorem dig_coarse {f : ℝ → Ω → ℝ} {n K : ℕ} (hK : 0 < K) (x : ℝ) :
    dig μ n f (x / K) = (∫ s in x..x + K, ∫ ω, f (s / (K * n : ℕ)) ω ∂μ) / K := by
  have hK' : (K : ℝ) ≠ 0 := by positivity
  have := intervalIntegral.integral_comp_add_mul (a := (0 : ℝ)) (b := 1) (fun s => ∫ ω, f (s / (K * n : ℕ)) ω ∂μ) hK' x
  simp only [mul_zero, add_zero, mul_one, smul_eq_mul] at this
  refine Eq.trans ?_ (this.trans (div_eq_inv_mul _ _).symm)
  unfold dig
  refine intervalIntegral.integral_congr fun τ _ => ?_
  have e : (x / K + τ) / n = (x + K * τ) / (K * n : ℕ) := by
    push_cast; rw [← div_div]; congr 1; field_simp
  simp only [e]

end

section
variable (μ : Measure Ω) [IsProbabilityMeasure μ]

/-! ### B1: covariance on one tile -/

theorem prod_le (a b m : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) (h1 : m ≤ a) (h2 : m ≤ b) :
    m - a * b ≤ cw a * cw b := by
  have h3 : m - a * b ≤ a * (1 - b) := by nlinarith
  have h4 : m - a * b ≤ b * (1 - a) := by nlinarith
  rcases le_total 0 (m - a * b) with h | h
  · rw [cw, cw, ← Real.sqrt_mul (mul_nonneg ha (by linarith))]
    refine Real.le_sqrt_of_sq_le ?_
    calc (m - a * b) ^ 2 = (m - a * b) * (m - a * b) := by ring
      _ ≤ (a * (1 - b)) * (b * (1 - a)) := mul_le_mul h3 h4 h (h.trans h3)
      _ = _ := by ring
  · exact h.trans (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

theorem cw3_eq {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) : cw3 a = (a ^ 3 * (1 - a)) ^ (1 / 4 : ℝ) := by
  rw [cw3, Real.mul_rpow (by positivity) (by linarith), ← Real.rpow_natCast, ← Real.rpow_mul ha]
  norm_num

theorem le_prod (a b m : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) (h0 : 0 ≤ m) (h1 : a + b - 1 ≤ m) :
    a * b - m ≤ cw a * cw b ∧ a * b - m ≤ cw3 a * cw3 b := by
  have h3 : a * b - m ≤ a * b := by linarith
  have h4 : a * b - m ≤ (1 - a) * (1 - b) := by nlinarith
  have a' : 0 ≤ 1 - a := by linarith
  have b' : 0 ≤ 1 - b := by linarith
  rw [cw3_eq ha ha1, cw3_eq hb hb1, ← Real.mul_rpow (by positivity) (by positivity)]
  rcases le_total 0 (a * b - m) with h | h
  · constructor
    · rw [cw, cw, ← Real.sqrt_mul (mul_nonneg ha (by linarith))]
      refine Real.le_sqrt_of_sq_le ?_
      calc (a * b - m) ^ 2 = (a * b - m) * (a * b - m) := by ring
        _ ≤ (a * b) * ((1 - a) * (1 - b)) := mul_le_mul h3 h4 h (h.trans h3)
        _ = _ := by ring
    · have e : a * b - m = ((a * b - m) ^ 4) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h]; norm_num
      rw [e]
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      calc (a * b - m) ^ 4 = (a * b - m) ^ 3 * (a * b - m) := by ring
        _ ≤ (a * b) ^ 3 * ((1 - a) * (1 - b)) := mul_le_mul (pow_le_pow_left₀ h h3 3) h4 h (by positivity)
        _ = _ := by ring
  · exact ⟨h.trans (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), h.trans (by positivity)⟩

theorem cw_le {lo hi a : ℝ} (h0 : 0 ≤ lo) (h1 : hi ≤ 1) (h : lo ≤ a) (h' : a ≤ hi) :
    cw a ≤ if hi ≤ 1 / 2 then cw hi else if 1 / 2 ≤ lo then cw lo else 1 / 2 := by
  split_ifs with c1 c2
  · exact Real.sqrt_le_sqrt (by nlinarith)
  · exact Real.sqrt_le_sqrt (by nlinarith)
  · exact Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith [sq_nonneg (a - 1 / 2)]⟩

theorem cw3_up {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 3 / 4) : cw3 a ≤ cw3 b := by
  rw [cw3_eq ha (by linarith), cw3_eq (by linarith) (by linarith)]
  refine Real.rpow_le_rpow (mul_nonneg (by positivity) (by linarith)) ?_ (by norm_num)
  have h0 : 0 ≤ b := ha.trans hab
  have q : (a + b) * (a ^ 2 + b ^ 2) ≤ b ^ 2 + a * b + a ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg b) (sub_nonneg.2 hb), mul_nonneg (mul_nonneg ha h0) (sub_nonneg.2 hb),
      mul_nonneg (sq_nonneg a) (sub_nonneg.2 hb), mul_nonneg (sq_nonneg a) (sub_nonneg.2 (hab.trans hb)),
      mul_nonneg h0 (sub_nonneg.2 hab), mul_nonneg ha (sub_nonneg.2 hab)]
  nlinarith [mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 q)]

theorem cw3_down {a b : ℝ} (ha : 3 / 4 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : cw3 b ≤ cw3 a := by
  rw [cw3_eq (a := b) (by linarith) hb, cw3_eq (a := a) (by linarith) (by linarith)]
  have h0 : 0 ≤ b := by linarith
  refine Real.rpow_le_rpow (mul_nonneg (by positivity) (by linarith)) ?_ (by norm_num)
  have q : b ^ 2 + a * b + a ^ 2 ≤ (a + b) * (a ^ 2 + b ^ 2) := by
    nlinarith [mul_nonneg (show 0 ≤ a + b - 3 / 2 by linarith) (show 0 ≤ a ^ 2 + b ^ 2 by positivity), sq_nonneg (a - b)]
  nlinarith [mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 q)]

theorem cw3_le {lo hi a : ℝ} (h0 : 0 ≤ lo) (h1 : hi ≤ 1) (h : lo ≤ a) (h' : a ≤ hi) :
    cw3 a ≤ if hi ≤ 3 / 4 then cw3 hi else if 3 / 4 ≤ lo then cw3 lo else cw3 (3 / 4) := by
  split_ifs with c1 c2
  · exact cw3_up (h0.trans h) h' c1
  · exact cw3_down c2 h (h'.trans h1)
  · rcases le_total a (3 / 4) with c | c
    · exact cw3_up (h0.trans h) c le_rfl
    · exact cw3_down le_rfl c (h'.trans h1)

/-! ### Digits -/

theorem dig_mem {n : ℕ} {f : ℝ → Ω → ℝ} (hf : Ind f) (x : ℝ) : 0 ≤ dig μ n f x ∧ dig μ n f x ≤ 1 := by
  have := ((hf.bd.comp (c := fun τ => (x + τ) / n) (by fun_prop)).av μ).int_mem zero_le_one
  simpa [dig] using this

theorem dig_per {n : ℕ} (hn : 0 < n) {f : ℝ → Ω → ℝ} (hf : Ind f) (x : ℝ) : dig μ n f (x + n) = dig μ n f x := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  unfold dig
  refine intervalIntegral.integral_congr fun τ _ => ?_
  have e : (x + n + τ) / n = (x + τ) / n + 1 := by field_simp; ring
  simp only [e, hf.per]

/-- The mean over the whole circle. -/
theorem mean_eq {n : ℕ} (hn : 0 < n) {f : ℝ → Ω → ℝ} (hf : Ind f) :
    ∫ t in (0 : ℝ)..1, ∫ ω, f t ω ∂μ = (∑ i ∈ range n, dig μ n f i) / n := by
  rw [(hf.bd.av μ).split hn]
  simp [dig]

/-- A tile that is turned by a part of the cell. -/
theorem dig_turn {n : ℕ} (hn : 0 < n) {f : ℝ → Ω → ℝ} (hf : Ind f) :
    ∃ ε : ℤ → ℝ → ℝ, (∀ i g, ε (i + n) g = ε i g) ∧ ∀ (i : ℤ), ∀ g ∈ Set.Icc (0 : ℝ) 1,
      dig μ n f (i + g) = (1 - g) * dig μ n f i + g * dig μ n f (i + 1 : ℤ) + (ε (i + 1) g - ε i g) ∧
      |ε i g| ≤ dig μ n f i * (1 - dig μ n f i) := by
  have hF : Bd1 (fun s => ∫ ω, f (s / n) ω ∂μ) := (hf.bd.comp (c := fun s => s / n) (by fun_prop)).av μ
  have hn' : (n : ℝ) ≠ 0 := by positivity
  refine ⟨fun i g => (∫ s in (i : ℝ)..i + g, ∫ ω, f (s / n) ω ∂μ) - g * dig μ n f i, ?_, ?_⟩
  · intro i g
    dsimp only
    have h1 := intervalIntegral.integral_comp_add_right (a := (i : ℝ)) (b := i + g) (fun s => ∫ ω, f (s / n) ω ∂μ) (n : ℝ)
    have h2 : ∀ s : ℝ, (s + n) / n = s / n + 1 := fun s => by field_simp
    simp only [h2, hf.per] at h1
    push_cast
    rw [dig_per μ hn hf, h1, add_right_comm]
  · intro i g hg
    dsimp only
    constructor
    · have h1 := intervalIntegral.integral_add_adjacent_intervals (hF.ii i (i + g)) (hF.ii (i + g) (i + g + 1))
      have h2 := intervalIntegral.integral_add_adjacent_intervals (hF.ii i (i + 1)) (hF.ii (i + 1) (i + g + 1))
      have h3 : (i : ℝ) + 1 + g = i + g + 1 := by ring
      have d1 := dig_eq μ (f := f) n (i + g)
      have d2 := dig_eq μ (f := f) n i
      push_cast
      rw [h3]
      linear_combination d1 - d2 + h1 - h2
    · have := hF.part i hg
      rwa [← dig_eq μ (f := f) n i] at this

/-- Turned tiles from the digits of `K` parts of a cell (`K = 4` in `strings2`); the error is that of the entering and the leaving part. -/
theorem dig_part {n K : ℕ} (hn : 0 < n) (hK : 0 < K) {f : ℝ → Ω → ℝ} (hf : Ind f) (J : ℤ) {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    |dig μ n f ((J + δ) / K) - ((1 - δ) * dig μ n f (J / K) + δ * dig μ n f ((J + 1) / K))| ≤
      (dig μ (K * n) f J * (1 - dig μ (K * n) f J) + dig μ (K * n) f (J + K) * (1 - dig μ (K * n) f (J + K))) / K ∧
    dig μ n f (J / K) = (∑ t ∈ range K, dig μ (K * n) f (J + t)) / K := by
  have hF : Bd1 (fun s => ∫ ω, f (s / (K * n : ℕ)) ω ∂μ) := (hf.bd.comp (c := fun s => s / (K * n : ℕ)) (by fun_prop)).av μ
  have hK' : (0 : ℝ) < K := by positivity
  constructor
  · rw [dig_coarse μ hK, dig_coarse μ hK, dig_coarse μ hK]
    have p1 := hF.part J hδ
    have p2 := hF.part (J + K) hδ
    rw [← dig_eq μ (f := f) (K * n) J] at p1
    rw [← dig_eq μ (f := f) (K * n) (J + K)] at p2
    have d1 := dig_eq μ (f := f) (K * n) J
    have d2 := dig_eq μ (f := f) (K * n) (J + K)
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hF.ii J (J + δ)) (hF.ii (J + δ) (J + δ + K))
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hF.ii J (J + K)) (hF.ii (J + K) (J + δ + K))
    have h3 := intervalIntegral.integral_add_adjacent_intervals (hF.ii J (J + 1)) (hF.ii (J + 1) (J + 1 + K))
    have h4 := intervalIntegral.integral_add_adjacent_intervals (hF.ii J (J + K)) (hF.ii (J + K) (J + 1 + K))
    rw [show (J : ℝ) + K + δ = J + δ + K by ring] at p2
    rw [show (J : ℝ) + K + 1 = J + 1 + K by ring] at d2
    rw [mul_div_assoc', mul_div_assoc', ← add_div, ← sub_div, abs_div, abs_of_pos hK']
    refine div_le_div_of_nonneg_right ?_ hK'.le
    rw [abs_le] at p1 p2 ⊢
    constructor
    · linear_combination p1.2 + p2.1 - h1 + h2 + δ * (h3 - h4) + δ * d1 - δ * d2
    · linear_combination p1.1 + p2.2 + h1 - h2 - δ * (h3 - h4) - δ * d1 + δ * d2
  · rw [dig_coarse μ hK]
    congr 1
    have h1 := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := fun s => ∫ ω, f (s / (K * n : ℕ)) ω ∂μ)
      (a := fun t : ℕ => (J : ℝ) + t) (n := K) (fun i _ => hF.ii _ _)
    simp only [Nat.cast_zero, add_zero] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [dig_eq]
    push_cast
    rw [add_assoc]

/-! ### Decompositions add up -/

theorem Dec.add {n : ℕ} {a A dl rs a' A' dl' rs' : ℤ → ℝ} (h : Dec n a A dl rs) (h' : Dec n a' A' dl' rs') :
    Dec n (fun i => a i + a' i) (fun i => A i + A' i) (fun i => dl i + dl' i) (fun i => rs i + rs' i) := by
  obtain ⟨E, ρ, pE, hE⟩ := h
  obtain ⟨E', ρ', pE', hE'⟩ := h'
  refine ⟨fun i => E i + E' i, fun i => ρ i + ρ' i, fun i => by simp only [pE, pE'], fun i => ⟨?_, ?_, ?_⟩⟩
  · linear_combination (hE i).1 + (hE' i).1
  · exact (abs_add_le _ _).trans (add_le_add (hE i).2.1 (hE' i).2.1)
  · exact (abs_add_le _ _).trans (add_le_add (hE i).2.2 (hE' i).2.2)

theorem Dec.smul {n : ℕ} {a A dl rs : ℤ → ℝ} (h : Dec n a A dl rs) (c : ℝ) :
    Dec n (fun i => c * a i) (fun i => c * A i) (fun i => |c| * dl i) (fun i => |c| * rs i) := by
  obtain ⟨E, ρ, pE, hE⟩ := h
  refine ⟨fun i => c * E i, fun i => c * ρ i, fun i => by simp only [pE], fun i => ⟨?_, ?_, ?_⟩⟩
  · linear_combination c * (hE i).1
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hE i).2.1 (abs_nonneg _)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hE i).2.2 (abs_nonneg _)

theorem Dec.mono {n : ℕ} {a A dl rs dl' rs' : ℤ → ℝ} (h : Dec n a A dl rs) (h1 : ∀ i, dl i ≤ dl' i) (h2 : ∀ i, rs i ≤ rs' i) :
    Dec n a A dl' rs' := by
  obtain ⟨E, ρ, pE, hE⟩ := h
  exact ⟨E, ρ, pE, fun i => ⟨(hE i).1, (hE i).2.1.trans (h1 i), (hE i).2.2.trans (h2 i)⟩⟩

theorem Dec.trans {n : ℕ} {a A B dl rs dl' rs' : ℤ → ℝ} (h : Dec n a A dl rs) (h' : Dec n A B dl' rs') :
    Dec n a B (fun i => dl i + dl' i) (fun i => rs i + rs' i) := by
  obtain ⟨E, ρ, pE, hE⟩ := h
  obtain ⟨E', ρ', pE', hE'⟩ := h'
  refine ⟨fun i => E i + E' i, fun i => ρ i + ρ' i, fun i => by simp only [pE, pE'], fun i => ⟨?_, ?_, ?_⟩⟩
  · linear_combination (hE i).1 + (hE' i).1
  · exact (abs_add_le _ _).trans (add_le_add (hE i).2.1 (hE' i).2.1)
  · exact (abs_add_le _ _).trans (add_le_add (hE i).2.2 (hE' i).2.2)

/-! ### B5: the pair bound -/

/-- A convex combination of two numbers with the same bound. -/
theorem abs_comb_le {p x y c : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hx : |x| ≤ c) (hy : |y| ≤ c) : |(1 - p) * x + p * y| ≤ c := by
  obtain ⟨h0, h1⟩ := hp
  rw [abs_le] at *
  constructor <;> nlinarith

/-- The digits against the bilinear main part, at a multiple of the cell. -/
theorem digits_main {n : ℕ} (hn : 0 < n) {f h : ℝ → ℝ → Ω → ℝ} {X Y : Str} {J J' : Set ℝ} (hX : X.Holds J μ n f) (hY : Y.Holds J' μ n h)
    {p p' : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp' : p' ∈ Set.Icc (0 : ℝ) 1) (hJ : p ∈ J) (hJ' : p' ∈ J') (k : ℤ) :
    |dcor n (fun i => dig μ n (f p) i) (fun i => dig μ n (h p') i) k - main n X Y p p' k| ≤
      dcor n X.dl Y.gr0 k + dcor n X.gr Y.dl k + dcor n X.rs Y.up k + dcor n X.up Y.rs k := by
  have hn' : (0 : ℝ) < n := by positivity
  have key := sum_dec (n := n) k (hX.dec p hJ) (hY.dec p' hJ') (up := X.up) (gr := X.gr) (up' := Y.up) (gr0' := Y.gr0)
    (fun i => by have := dig_per μ hn (hX.ind p hJ) i; push_cast; exact this)
    (fun i => by simp only [(hY.per i).1, (hY.per i).2.1])
    (fun i => by rw [abs_of_nonneg (dig_mem μ (hX.ind p hJ) i).1]; exact hX.up_dig p hJ i)
    (fun i => abs_comb_le hp' (hY.up_node i).1 (hY.up_node i).2)
    (fun i => (hX.gr_dig p hJ i).1)
    (fun i => by
      have := abs_comb_le hp' (hY.gr0_node i).1 (hY.gr0_node i).2
      refine le_of_eq_of_le ?_ this
      congr 1; ring)
  have em : main n X Y p p' k =
      (∑ i ∈ range n, ((1 - p) * X.m0 i + p * X.m1 i) * ((1 - p') * Y.m0 (i + k) + p' * Y.m1 (i + k))) / n := by
    simp only [main, dcor, mul_div_assoc', ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [em]
  simp only [dcor, ← add_div, ← sub_div]
  rw [abs_div, abs_of_pos hn']
  exact div_le_div_of_nonneg_right key hn'.le

/-- The digits of turned tiles against the bilinear main part. -/
theorem turned_main {n : ℕ} (hn : 0 < n) {f h : ℝ → ℝ → Ω → ℝ} {X Y : Str} {J J' : Set ℝ} (hX : X.Holds J μ n f) (hY : Y.Holds J' μ n h)
    {p p' g : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp' : p' ∈ Set.Icc (0 : ℝ) 1) (hJ : p ∈ J) (hJ' : p' ∈ J') (hg : g ∈ Set.Icc (0 : ℝ) 1) (k : ℤ) :
    |(∑ i ∈ range n, dig μ n (f p) i * dig μ n (h p') ((i + k : ℤ) + g)) / n -
        ((1 - g) * main n X Y p p' k + g * main n X Y p p' (k + 1))| ≤
      (1 - g) * lin n X Y k + g * lin n X Y (k + 1) := by
  have hn' : (0 : ℝ) < n := by positivity
  obtain ⟨ε, pε, hε⟩ := dig_turn μ hn (hY.ind p' hJ')
  set a : ℤ → ℝ := fun i => dig μ n (f p) i with ha
  set b : ℤ → ℝ := fun i => dig μ n (h p') i with hb
  have pa : ∀ i, a (i + n) = a i := fun i => by
    have := dig_per μ hn (hX.ind p hJ) i
    simp only [ha]; push_cast; exact this
  set T : ℝ := ∑ i ∈ range n, a i * (ε (i + k + 1) g - ε (i + k) g) with hT
  have eT : (∑ i ∈ range n, dig μ n (f p) i * dig μ n (h p') ((i + k : ℤ) + g)) / n =
      (1 - g) * dcor n a b k + g * dcor n a b (k + 1) + T / n := by
    simp only [dcor, hT, mul_div_assoc', ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [((hε (i + k) g hg).1), ← add_assoc]
    simp only [ha, hb]
    push_cast
    ring
  have eb : ∀ i, |ε i g| ≤ Y.va i := fun i => ((hε i g hg).2).trans (hY.va_dig p' hJ' i)
  have s0 : ∑ i ∈ range n, a (i + 1) * ε (i + k + 1) g = ∑ i ∈ range n, a i * ε (i + k) g := by
    rw [← sum_shift (n := n) (F := fun i => a i * ε (i + k) g) (by
      intro i
      show a (i + n) * ε (i + n + k) g = _
      rw [show i + (n : ℤ) + k = i + k + n by ring, pε, pa]) 1]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2; ring
  have s1 : ∑ i ∈ range n, a (i - 1) * ε (i + k) g = ∑ i ∈ range n, a i * ε (i + k + 1) g := by
    rw [← sum_shift (n := n) (F := fun i => a (i - 1) * ε (i + k) g) (by
      intro i
      show a (i + n - 1) * ε (i + n + k) g = _
      rw [show i + (n : ℤ) + k = i + k + n by ring, show i + (n : ℤ) - 1 = i - 1 + n by ring, pε, pa]) 1]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [add_sub_cancel_right]
    congr 2; ring
  have T0 : |T / n| ≤ dcor n X.gr Y.va k := by
    have b0 := abs_sum_mul_le (n := n) (x := fun i => a i - a (i - 1)) (y := fun i => ε (i + k) g)
      (u := fun i => X.gr i) (v := fun i => Y.va (i + k)) (fun i => by
        have := (hX.gr_dig p hJ (i - 1)).2
        rw [sub_add_cancel] at this
        exact this) (fun i => eb _)
    have e : T = -∑ i ∈ range n, (a i - a (i - 1)) * ε (i + k) g := by
      simp only [hT, mul_sub, sub_mul, Finset.sum_sub_distrib, s1]; ring
    rw [abs_div, abs_of_pos hn', e, abs_neg]
    exact div_le_div_of_nonneg_right b0 hn'.le
  have T1 : |T / n| ≤ dcor n X.gr Y.va (k + 1) := by
    have b0 := abs_sum_mul_le (n := n) (x := fun i => a (i + 1) - a i) (y := fun i => ε (i + k + 1) g)
      (u := fun i => X.gr i) (v := fun i => Y.va (i + k + 1)) (fun i => (hX.gr_dig p hJ i).1) (fun i => eb _)
    have e : T = -∑ i ∈ range n, (a (i + 1) - a i) * ε (i + k + 1) g := by
      simp only [hT, mul_sub, sub_mul, Finset.sum_sub_distrib, s0]; ring
    rw [abs_div, abs_of_pos hn', e, abs_neg]
    simp only [dcor, ← add_assoc]
    exact div_le_div_of_nonneg_right b0 hn'.le
  have m0 := digits_main μ hn hX hY hp hp' hJ hJ' k
  have m1 := digits_main μ hn hX hY hp hp' hJ hJ' (k + 1)
  rw [eT]
  simp only [lin]
  obtain ⟨g0, g1⟩ := hg
  have g1' : 0 ≤ 1 - g := by linarith
  rw [abs_le] at m0 m1 T0 T1 ⊢
  constructor
  · linear_combination (1 - g) * m0.1 + g * m1.1 + (1 - g) * T0.1 + g * T1.1
  · linear_combination (1 - g) * m0.2 + g * m1.2 + (1 - g) * T0.2 + g * T1.2

/-- The mean of a product, tile by tile. -/
theorem cor_tiles {n : ℕ} (hn : 0 < n) {f h : ℝ → Ω → ℝ} (hf : Ind f) (hh : Ind h) (g : ℝ) (k : ℤ) :
    ∃ m : ℕ → ℝ, cor μ f h ((k + g) / n) = (∑ i ∈ range n, m i) / n ∧ ∀ i : ℕ,
      0 ≤ m i ∧ m i ≤ dig μ n f i ∧ m i ≤ dig μ n h ((i + k : ℤ) + g) ∧ dig μ n f i + dig μ n h ((i + k : ℤ) + g) - 1 ≤ m i := by
  have hc : Bd (fun t ω => f t ω * h (t + (k + g) / n) ω) :=
    hf.bd.mul (hh.bd.comp (c := fun t => t + (k + g) / n) (by fun_prop))
  refine ⟨_, (hc.av μ).split hn, fun i => ?_⟩
  have := Bd.prod_mem μ (hf.bd.comp (c := fun τ => ((i : ℝ) + τ) / n) (by fun_prop))
    (hh.bd.comp (c := fun τ => ((i + k : ℤ) + g + τ) / n) (by fun_prop))
  have e : ∀ τ : ℝ, ((i : ℝ) + τ) / n + (k + g) / n = ((i + k : ℤ) + g + τ) / n := fun τ => by
    push_cast; rw [← add_div]; congr 1; ring
  simp only [e]
  exact this

theorem cw_nonneg (a : ℝ) : 0 ≤ cw a := Real.sqrt_nonneg _
theorem cw3_nonneg {a : ℝ} (h : 0 ≤ a) (h1 : a ≤ 1) : 0 ≤ cw3 a :=
  mul_nonneg (Real.rpow_nonneg h _) (Real.rpow_nonneg (by linarith) _)

/-- **The pair bound**, both sides: at the angle `(k + g) / n`. The covariance term `k` serves the whole cell of angles. -/
theorem cor_abs {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {f h : ℝ → ℝ → Ω → ℝ} {X Y : Str} {J J' : Set ℝ} (hX : X.Holds J μ n f) (hY : Y.Holds J' μ n h)
    {p p' g : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp' : p' ∈ Set.Icc (0 : ℝ) 1) (hJ : p ∈ J) (hJ' : p' ∈ J') (hg : g ∈ Set.Icc (0 : ℝ) 1) (k : ℤ) :
    |cor μ (f p) (h p') ((k + g) / n) - ((1 - g) * main n X Y p p' k + g * main n X Y p p' (k + 1))| ≤
      dcor n X.w Y.wt k + ((1 - g) * lin n X Y k + g * lin n X Y (k + 1)) := by
  have hn' : (0 : ℝ) < n := by positivity
  obtain ⟨m, em, hm⟩ := cor_tiles μ hn (hX.ind p hJ) (hY.ind p' hJ') g k
  have tm := turned_main μ hn hX hY hp hp' hJ hJ' hg k
  rw [em]
  have cv : |(∑ i ∈ range n, m i) / n - (∑ i ∈ range n, dig μ n (f p) i * dig μ n (h p') ((i + k : ℤ) + g)) / n| ≤
      dcor n X.w Y.wt k := by
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hn']
    refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)) hn'.le
    obtain ⟨h0, h1, h2, h3⟩ := hm i
    have da := dig_mem μ (n := n) (hX.ind p hJ) i
    have db := dig_mem μ (n := n) (hY.ind p' hJ') ((i + k : ℤ) + g)
    have q1 := prod_le _ _ _ da.1 da.2 db.1 db.2 h1 h2
    have q2 := (le_prod _ _ _ da.1 da.2 db.1 db.2 h0 h3).1
    have w1 : cw (dig μ n (f p) i) ≤ X.w i := (hX.w_dig p hJ i).1
    have w2 := (hY.wt_dig p' hJ' (i + k) g hg).1
    have q3 := mul_le_mul w1 w2 (cw_nonneg _) ((cw_nonneg _).trans w1)
    rw [abs_le]
    constructor <;> linarith
  rw [abs_le] at cv tm ⊢
  constructor <;> linarith [cv.1, cv.2, tm.1, tm.2]

/-- **The pair bound**, lower side with the smaller covariance factor. -/
theorem cor_ge {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {f h : ℝ → ℝ → Ω → ℝ} {X Y : Str} {J J' : Set ℝ} (hX : X.Holds J μ n f) (hY : Y.Holds J' μ n h)
    {p p' g : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp' : p' ∈ Set.Icc (0 : ℝ) 1) (hJ : p ∈ J) (hJ' : p' ∈ J') (hg : g ∈ Set.Icc (0 : ℝ) 1) (k : ℤ) :
    (1 - g) * main n X Y p p' k + g * main n X Y p p' (k + 1) -
      (dcor n X.w3 Y.w3t k + ((1 - g) * lin n X Y k + g * lin n X Y (k + 1))) ≤ cor μ (f p) (h p') ((k + g) / n) := by
  have hn' : (0 : ℝ) < n := by positivity
  obtain ⟨m, em, hm⟩ := cor_tiles μ hn (hX.ind p hJ) (hY.ind p' hJ') g k
  have tm := turned_main μ hn hX hY hp hp' hJ hJ' hg k
  rw [em]
  have cv : (∑ i ∈ range n, dig μ n (f p) i * dig μ n (h p') ((i + k : ℤ) + g)) / n - (∑ i ∈ range n, m i) / n ≤
      dcor n X.w3 Y.w3t k := by
    rw [← sub_div, ← Finset.sum_sub_distrib]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) hn'.le
    obtain ⟨h0, h1, h2, h3⟩ := hm i
    have da := dig_mem μ (n := n) (hX.ind p hJ) i
    have db := dig_mem μ (n := n) (hY.ind p' hJ') ((i + k : ℤ) + g)
    have q2 := (le_prod _ _ _ da.1 da.2 db.1 db.2 h0 h3).2
    have w1 : cw3 (dig μ n (f p) i) ≤ X.w3 i := (hX.w_dig p hJ i).2
    have w2 := (hY.wt_dig p' hJ' (i + k) g hg).2
    exact q2.trans (mul_le_mul w1 w2 (cw3_nonneg db.1 db.2) ((cw3_nonneg da.1 da.2).trans w1))
  rw [abs_le] at tm
  linarith [tm.1]

/-- One-distance means: only the rests count, the partial sums cancel. -/
theorem mean_abs {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {f : ℝ → ℝ → Ω → ℝ} {X : Str} {J : Set ℝ} (hX : X.Holds J μ n f) {p : ℝ} (hJ : p ∈ J) :
    |(∫ t in (0 : ℝ)..1, ∫ ω, f p t ω ∂μ) - ((1 - p) * ((∑ i ∈ range n, X.m0 i) / n) + p * ((∑ i ∈ range n, X.m1 i) / n))| ≤
      (∑ i ∈ range n, X.rs i) / n := by
  have hn' : (0 : ℝ) < n := by positivity
  rw [mean_eq μ hn (hX.ind p hJ)]
  obtain ⟨E, ρ, pE, hE⟩ := hX.dec p hJ
  have s1 : ∑ i ∈ range n, E (i - 1) = ∑ i ∈ range n, E i := by
    simpa [sub_eq_add_neg] using sum_shift pE (-1)
  have e : (∑ i ∈ range n, dig μ n (f p) i) / n - ((1 - p) * ((∑ i ∈ range n, X.m0 i) / n) + p * ((∑ i ∈ range n, X.m1 i) / n)) =
      (∑ i ∈ range n, ρ i) / n := by
    have h1 : ∑ i ∈ range n, dig μ n (f p) i = (1 - p) * ∑ i ∈ range n, X.m0 i + p * ∑ i ∈ range n, X.m1 i +
        (∑ i ∈ range n, E i - ∑ i ∈ range n, E (i - 1)) + ∑ i ∈ range n, ρ i := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (hE i).1
    rw [h1, s1]; ring
  rw [e, abs_div, abs_of_pos hn']
  exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (hE i).2.2)) hn'.le
end
end SigmaFifteen.Tile

