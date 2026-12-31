import Solutions.Sigma15.SxD4
import Solutions.Sigma15.SxD1
import Solutions.Sigma15.SxA3
/-!
# The string program: a region that is not computed (`halfs`)

Digits between `0` and `1` are `1/2` up to `1/2`.
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Sx
open SigmaFifteen.Num hiding Fmt posE endP endOK
open MeasureTheory SigmaFourteen Tile
open SigmaFifteen.NF (Fmt)
variable {F : Fmt} {w : ℕ} {σ : Bool}

/-- `halfs` on the accumulators -/
def halfN (F : Fmt) (s : Bool) : ℕ → ℕ → NF.Acc → NF.Acc
  | 0, _, A => A
  | fuel + 1, i, A => halfN F s fuel (i + 1) (A.first F s i (F.T / 2) (F.T / 2) (F.T - F.T / 2))
theorem hom_halfs (hn : 0 < F.n) (s : Bool) : ∀ fuel i, Hom F w σ (halfs F.n F.T w (sx s σ) fuel i) (halfN F s fuel i)
  | 0, _ => Hom.id
  | fuel + 1, i => (hom_halfs hn s fuel (i + 1)).comp (hom_first hn s i _ _ _)
/-- the tiles `i, …, i + f - 1` -/
def cnt (n i f : ℕ) (x : ℤ) : ℤ := ∑ j ∈ Finset.range f, tat n (i + j) x
theorem halfN_eq : ∀ (f i : ℕ) (A : NF.Acc), halfN F true f i A =
    ⟨fun x => A.U0 x + (F.T / 2 : ℕ) * cnt F.n i f x, fun x => A.U1 x + (F.T / 2 : ℕ) * cnt F.n i f x, A.V0, A.V1, A.DL, fun x => A.RS x + (F.T - F.T / 2 : ℕ) * cnt F.n i f x, A.R, A.C⟩
  | 0, i, A => by simp [halfN, cnt]
  | f + 1, i, A => by
    have e : ∀ x, cnt F.n i (f + 1) x = tat F.n i x + cnt F.n (i + 1) f x := fun x => by
      unfold cnt; rw [Finset.sum_range_succ', add_comm]; simp only [Nat.add_zero]
      congr 1; exact Finset.sum_congr rfl fun j _ => by rw [show i + (j + 1) = i + 1 + j by ring]
    rw [halfN, halfN_eq f (i + 1)]
    simp only [NF.Acc.first, NF.sput, NF.put, sgz, if_true, e, Pi.add_apply]
    congr 1 <;> funext x <;> push_cast <;> ring
theorem cnt_all {n : ℕ} (hn : 0 < n) (x : ℤ) : cnt n 0 n x = 1 := by
  have h1 := Int.emod_nonneg x (show (n : ℤ) ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos x (show (0 : ℤ) < n by omega)
  unfold cnt
  rw [Finset.sum_eq_single_of_mem (x % n).toNat (Finset.mem_range.2 (by omega)) fun j hj hne => ?_]
  · rw [zero_add, tat_iff hn, if_pos (Nat.mod_eq_of_lt (by omega))]
  · rw [zero_add, tat_iff hn, if_neg]; rw [Nat.mod_eq_of_lt (Finset.mem_range.1 hj)]; exact hne
theorem good_halfs (hF : F.OK) {d : ℝ → ℤ → ℝ} (hd : ∀ p i, 0 ≤ d p i ∧ d p i ≤ 1) : NF.Good F 0 (halfN F true F.n 0 NF.Acc.zero) d := by
  have hn : 0 < F.n := by have := hF.n64; omega
  have T0 : (0 : ℝ) < F.T := hF.rT_pos
  rw [halfN_eq]
  simp only [cnt_all hn, mul_one, NF.Acc.zero, Pi.zero_apply, zero_add]
  refine ⟨⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => le_rfl, fun _ => Int.natCast_nonneg _⟩, fun p _ => ?_⟩
  refine ⟨fun _ => 0, fun i => d p i - (F.T / 2 : ℕ) / F.T, fun _ => rfl, fun i => ⟨?_, by simp, ?_⟩⟩
  · generalize F.T / 2 = m
    simp only [NF.digZ, Pi.zero_apply]; push_cast; ring
  · have h1 : ((F.T / 2 : ℕ) : ℝ) ≤ (F.T - F.T / 2 : ℕ) := by exact_mod_cast (by omega)
    have h2 : ((F.T - F.T / 2 : ℕ) : ℝ) + (F.T / 2 : ℕ) = F.T := by exact_mod_cast (by omega)
    have h3 : ((F.T / 2 : ℕ) : ℝ) / F.T ≤ (F.T - F.T / 2 : ℕ) / F.T := div_le_div_of_nonneg_right h1 T0.le
    have h4 : ((F.T - F.T / 2 : ℕ) : ℝ) / F.T + (F.T / 2 : ℕ) / F.T = 1 := by rw [← add_div, h2, div_self T0.ne']
    have := hd p i
    generalize F.T / 2 = m at *
    rw [abs_le]
    beta_reduce
    rw [Int.cast_natCast]
    constructor <;> linarith
/-- digits are between `0` and `1` -/
theorem dN_unit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) (E : Ω → PQ) (r : ℝ) (i : ℤ) : 0 ≤ dN μ n E r i ∧ dN μ n E r i ≤ 1 := by
  have f0 : ∀ x y, 0 ≤ fN x y := fun x y => by unfold fN; split_ifs <;> norm_num
  have f1 : ∀ x y, fN x y ≤ 1 := fun x y => by unfold fN; split_ifs <;> norm_num
  unfold dN dig
  refine ⟨intervalIntegral.integral_nonneg zero_le_one fun _ _ => integral_nonneg fun _ => f0 _ _, ?_⟩
  have h : ‖∫ τ in (0 : ℝ)..1, ∫ ω, fN (circ r (2 * Real.pi * ((i + τ) / n))) (E ω) ∂μ‖ ≤ 1 * |1 - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ _ => ?_
    refine (norm_integral_le_of_norm_le_const (C := 1) (Filter.Eventually.of_forall fun ω => ?_)).trans (by simp)
    rw [Real.norm_eq_abs, abs_of_nonneg (f0 _ _)]; exact f1 _ _
  have h := (le_abs_self _).trans h
  simpa using h
/-- a region that is not computed -/
theorem GX.halfs (hF : F.OK) {X : Array ℕ} {a d : ℝ → ℤ → ℝ} (h : GX F X a) (hd : ∀ p i, 0 ≤ d p i ∧ d p i ≤ 1) :
    GX F (Sx.halfs F.n F.T w σ F.n 0 X) fun p i => a p i + sgn σ * w * d p i := by
  have hn : 0 < F.n := by have := hF.n64; omega
  exact GX.op (hom_halfs hn true F.n 0) (good_halfs hF hd) h
end SigmaFifteen.Sx
