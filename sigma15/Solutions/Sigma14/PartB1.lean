import Solutions.Sigma14.PartA3
import Solutions.Sigma14.ThreePoint
import Solutions.Sigma14.Triples
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
/-! Part B1: a function that is negative on all triangles gives `Neg`. -/
namespace SigmaFourteen.PartB
open Finset

/-- The kernel of a three-point certificate: rows `φ m r` as functions of the distance. -/
structure Cert where
  /-- number of modes -/
  NM : ℕ
  /-- length of the rows -/
  R : ℕ
  /-- entry `r` of the row of mode `m` at a distance -/
  φ : ℕ → ℕ → ℝ → ℝ
  /-- the constant row (mode `0` only) -/
  κ : ℕ → ℝ

namespace Cert
variable (c : Cert)
/-- `∑ₘ ⟨Rₘ x, Rₘ y⟩ Tₘ(u)` -/
noncomputable def P (x y u : ℝ) : ℝ :=
  ∑ m ∈ range c.NM, (∑ r ∈ range c.R, c.φ m r x * c.φ m r y) * (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval u
/-- the diagonal and linear part -/
noncomputable def dg (x : ℝ) : ℝ := c.P x x 1 + 2 * ∑ r ∈ range c.R, c.κ r * c.φ 0 r x
/-- the constant -/
noncomputable def C : ℝ := ∑ r ∈ range c.R, c.κ r ^ 2

theorem P_comm (x y u : ℝ) : c.P x y u = c.P y x u := by
  unfold P; simp only [mul_comm]

/-- `Q ≥ 0` at a center, for points with polar coordinates `(ρ j, θ j)`. -/
theorem center_nonneg {ι : Type*} [DecidableEq ι] (hNM : 0 < c.NM) (s : Finset ι) (ρ θ : ι → ℝ) :
    0 ≤ c.C + ∑ j ∈ s, c.dg (ρ j) + ∑ j ∈ s, ∑ l ∈ s.erase j, c.P (ρ j) (ρ l) (Real.cos (θ j - θ l)) := by
  have full : ∑ j ∈ s, ∑ l ∈ s, c.P (ρ j) (ρ l) (Real.cos (θ j - θ l)) =
      ∑ j ∈ s, c.P (ρ j) (ρ j) 1 + ∑ j ∈ s, ∑ l ∈ s.erase j, c.P (ρ j) (ρ l) (Real.cos (θ j - θ l)) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [← add_sum_erase s _ hj]; simp
  have sw : ∑ j ∈ s, ∑ l ∈ s, c.P (ρ j) (ρ l) (Real.cos (θ j - θ l)) =
      ∑ m ∈ range c.NM, ∑ r ∈ range c.R, ∑ j ∈ s, ∑ l ∈ s,
        c.φ m r (ρ j) * c.φ m r (ρ l) * Real.cos (m * (θ j - θ l)) := by
    simp only [P, sum_mul]
    rw [sum_congr rfl fun j _ => sum_comm, sum_comm]
    refine sum_congr rfl fun m _ => ?_
    rw [sum_congr rfl fun j _ => sum_comm, sum_comm]
    refine sum_congr rfl fun r _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
    rw [Polynomial.Chebyshev.T_real_cos]; push_cast; ring
  have key : 0 ≤ c.C + 2 * ∑ j ∈ s, ∑ r ∈ range c.R, c.κ r * c.φ 0 r (ρ j) +
      ∑ j ∈ s, ∑ l ∈ s, c.P (ρ j) (ρ l) (Real.cos (θ j - θ l)) := by
    rw [sw, ← add_sum_erase _ _ (mem_range.2 hNM)]
    have z : c.C + 2 * ∑ j ∈ s, ∑ r ∈ range c.R, c.κ r * c.φ 0 r (ρ j) +
        ∑ r ∈ range c.R, ∑ j ∈ s, ∑ l ∈ s, c.φ 0 r (ρ j) * c.φ 0 r (ρ l) * Real.cos ((0 : ℕ) * (θ j - θ l)) =
        ∑ r ∈ range c.R, (c.κ r + ∑ j ∈ s, c.φ 0 r (ρ j)) ^ 2 := by
      unfold C
      rw [sum_comm, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun r _ => ?_
      simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]
      rw [← sum_mul_sum, ← mul_sum]; ring
    have p : 0 ≤ ∑ m ∈ (range c.NM).erase 0, ∑ r ∈ range c.R, ∑ j ∈ s, ∑ l ∈ s,
        c.φ m r (ρ j) * c.φ m r (ρ l) * Real.cos (m * (θ j - θ l)) :=
      sum_nonneg fun m _ => sum_nonneg fun r _ => cos_kernel_nonneg s (fun j => c.φ m r (ρ j)) θ m
    have q : 0 ≤ ∑ r ∈ range c.R, (c.κ r + ∑ j ∈ s, c.φ 0 r (ρ j)) ^ 2 := sum_nonneg fun r _ => sq_nonneg _
    linarith
  have d : ∑ j ∈ s, c.dg (ρ j) = ∑ j ∈ s, c.P (ρ j) (ρ j) 1 + 2 * ∑ j ∈ s, ∑ r ∈ range c.R, c.κ r * c.φ 0 r (ρ j) := by
    simp only [dg, sum_add_distrib, mul_sum]
  rw [d]; rw [full] at key; linarith
end Cert

/-- A credit: `∑ A (u j) - (1/2) ∑∑ B (min ..)` is at most the maximum. -/
def Credit (A B : ℝ → ℝ) : Prop :=
  ∀ (s : Finset (Fin 14)) (u : Fin 14 → ℝ) (M : ℝ), 0 ≤ M → (∀ j ∈ s, 0 ≤ u j) → (∀ j ∈ s, u j ≤ M) →
    ∑ j ∈ s, A (u j) - (∑ j ∈ s, ∑ l ∈ s.erase j, B (min (u j) (u l))) / 2 ≤ M

/-- the cosine of the angle between the sides `x` and `y` opposite to `w` -/
noncomputable def cosl (x y w : ℝ) : ℝ := (x ^ 2 + y ^ 2 - w ^ 2) / (2 * x * y)

/-- the function of the three sides (one half of `Phi` in `opt.cpp`) -/
noncomputable def Phi (c : Cert) (A B g e : ℝ → ℝ) (x y z : ℝ) : ℝ :=
  3 * c.C / 156 + ((g x + c.dg x - A (e x)) + (g y + c.dg y - A (e y)) + (g z + c.dg z - A (e z))) / 12 +
    ((c.P x y (cosl x y z) + B (min (e x) (e y)) / 2) + (c.P x z (cosl x z y) + B (min (e x) (e z)) / 2) +
      (c.P y z (cosl y z x) + B (min (e y) (e z)) / 2))

theorem cosl_comm (x y w : ℝ) : cosl x y w = cosl y x w := by unfold cosl; congr 1 <;> ring

theorem Phi_swap12 (c : Cert) (A B g e : ℝ → ℝ) (x y z : ℝ) : Phi c A B g e x y z = Phi c A B g e y x z := by
  unfold Phi; rw [c.P_comm x y, cosl_comm x y, min_comm (e x) (e y)]; ring
theorem Phi_swap23 (c : Cert) (A B g e : ℝ → ℝ) (x y z : ℝ) : Phi c A B g e x y z = Phi c A B g e x z y := by
  unfold Phi; rw [c.P_comm y z, cosl_comm y z, min_comm (e y) (e z)]; ring

open PartA3 in
/-- complex coordinate -/
noncomputable def toC (v : PQ) : ℂ := ⟨v.1, √3 * v.2⟩

theorem norm_toC (v : PQ) : ‖toC v‖ = √(nsq v) := by
  rw [Complex.norm_def]; congr 1
  simp only [toC, Complex.normSq_mk, nsq]
  have : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  linear_combination v.2 ^ 2 * this

theorem cos_arg_sub (v w : PQ) (hv : v ≠ 0) (hw : w ≠ 0) :
    Real.cos ((toC v).arg - (toC w).arg) = cosl √(nsq v) √(nsq w) √(nsq (v - w)) := by
  have pv : 0 < nsq v := PartA3.nsq_pos hv
  have pw : 0 < nsq w := PartA3.nsq_pos hw
  have nv : toC v ≠ 0 := by rw [← norm_pos_iff, norm_toC]; exact Real.sqrt_pos.2 pv
  have nw : toC w ≠ 0 := by rw [← norm_pos_iff, norm_toC]; exact Real.sqrt_pos.2 pw
  have qv := Real.sqrt_pos.2 pv
  have qw := Real.sqrt_pos.2 pw
  rw [Real.cos_sub, Complex.cos_arg nv, Complex.cos_arg nw, Complex.sin_arg, Complex.sin_arg, norm_toC, norm_toC]
  unfold cosl
  have n0 : 0 ≤ nsq (v - w) := by unfold nsq; positivity
  rw [Real.sq_sqrt pv.le, Real.sq_sqrt pw.le, Real.sq_sqrt n0]
  have : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  simp only [toC]
  field_simp
  simp only [nsq, Prod.fst_sub, Prod.snd_sub]
  linear_combination (2 * v.2 * w.2) * this

theorem tri_ineq (v w : PQ) : √(nsq (v - w)) ≤ √(nsq v) + √(nsq w) := by
  rw [← norm_toC, ← norm_toC, ← norm_toC]
  have : toC (v - w) = toC v - toC w := by
    apply Complex.ext <;> simp [toC, mul_sub]
  rw [this]; exact norm_sub_le _ _

/-- **Reduction to sorted triangles.** -/
theorem neg_of_triangles (σ : ℝ) (hσ : 0 < σ) (c : Cert) (hNM : 0 < c.NM) (A B g e : ℝ → ℝ) (hcr : Credit A B)
    (hg : ∀ r, 0 < r → r ≤ 52 → σ * (Kbar r - budget) ≤ g r) (he0 : ∀ r, 0 < r → r ≤ 52 → 0 ≤ e r)
    (he : ∀ r, 0 < r → r ≤ 52 → e r ≤ σ * Ebar r)
    (h : ∀ x y z : ℝ, 0 < z → z ≤ y → y ≤ x → x ≤ 52 → x ≤ y + z → Phi c A B g e x y z < 0) : PartA3.Neg := by
  intro p hinj hd
  -- all triangles
  have hall : ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → x ≤ 52 → y ≤ 52 → z ≤ 52 → x ≤ y + z → y ≤ x + z → z ≤ x + y →
      Phi c A B g e x y z < 0 := by
    intro x y z hx hy hz x52 y52 z52 t1 t2 t3
    rcases le_total x y with a | a <;> rcases le_total y z with b | b <;> rcases le_total x z with d | d
    · rw [Phi_swap12, Phi_swap23, Phi_swap12]; exact h z y x hx a b z52 (by linarith)
    · have : x = z := by linarith
      have : x = y := by linarith
      rw [Phi_swap12, Phi_swap23, Phi_swap12]; exact h z y x hx a b z52 (by linarith)
    · rw [Phi_swap12, Phi_swap23]; exact h y z x hx d b y52 (by linarith)
    · rw [Phi_swap12]; exact h y x z hz d a y52 (by linarith)
    · rw [Phi_swap23, Phi_swap12]; exact h z x y hy a d z52 (by linarith)
    · rw [Phi_swap23]; exact h x z y hy b d x52 (by linarith)
    · have : x = z := by linarith
      exact h x y z hz b a x52 (by linarith)
    · exact h x y z hz b a x52 (by linarith)
  set D : Fin 14 → Fin 14 → ℝ := fun k j => √(nsq (p j - p k)) with hD
  have Dcomm : ∀ k j, D k j = D j k := fun k j => by simp only [hD]; rw [PartA3.nsq_neg_sub]
  have Dpos : ∀ k j, j ≠ k → 0 < D k j := fun k j hjk =>
    Real.sqrt_pos.2 (PartA3.nsq_pos (sub_ne_zero.2 fun q => hjk (hinj q)))
  have D52 : ∀ k j, D k j ≤ 52 := fun k j => by
    rw [hD]; exact Real.sqrt_le_iff.2 ⟨by norm_num, hd j k⟩
  have Dtri : ∀ k j l, D j l ≤ D k j + D k l := fun k j l => by
    have := tri_ineq (p l - p k) (p j - p k)
    simp only [sub_sub_sub_cancel_right] at this
    simp only [hD]; linarith
  -- the choice of the partner
  have hch : ∀ k : Fin 14, ∃ j ∈ univ.erase k, ∀ l ∈ univ.erase k, e (D k l) ≤ e (D k j) := fun k => by
    refine exists_max_image _ (fun j => e (D k j)) ?_
    rw [← card_pos, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; norm_num
  choose q hq1 hq2 using hch
  have hqne : ∀ k, q k ≠ k := fun k => ne_of_mem_erase (hq1 k)
  refine ⟨fun k => some (q k), fun k j hj => ?_, ?_⟩
  · rw [Option.mem_some_iff] at hj; rw [← hj]; exact hqne k
  have key := centres_neg (ι := Fin 14) 14 (by simp) (by norm_num) c.C
    (fun k j => g (D k j) + c.dg (D k j) - A (e (D k j)))
    (fun k j l => c.P (D k j) (D k l) (cosl (D k j) (D k l) (D j l)) + B (min (e (D k j)) (e (D k l))) / 2)
    (fun j k => by simp only [Dcomm j k]) (by
      intro a b d hba hda hdb
      have := hall (D a b) (D a d) (D b d) (Dpos _ _ hba) (Dpos _ _ hda) (Dpos _ _ hdb) (D52 _ _) (D52 _ _) (D52 _ _)
        (by have := Dtri d a b; rw [Dcomm d a, Dcomm d b] at this; exact this)
        (by have := Dtri b a d; rw [Dcomm b a] at this; exact this)
        (Dtri a b d)
      unfold Phi at this
      refine lt_of_le_of_lt (le_of_eq ?_) this
      rw [Dcomm d a, Dcomm d b, Dcomm b a, c.P_comm (D b d) (D a b), cosl_comm (D b d) (D a b),
        min_comm (e (D b d)) (e (D a b))]
      push_cast; ring)
  refine lt_of_mul_lt_mul_left (a := σ) ?_ hσ.le
  rw [mul_zero, mul_sum]
  refine lt_of_le_of_lt (sum_le_sum fun k _ => ?_) key
  have hc := c.center_nonneg hNM (univ.erase k) (fun j => D k j) (fun j => (toC (p j - p k)).arg)
  have hcs : ∑ j ∈ univ.erase k, ∑ l ∈ (univ.erase k).erase j,
      c.P (D k j) (D k l) (Real.cos ((toC (p j - p k)).arg - (toC (p l - p k)).arg)) =
      ∑ j ∈ univ.erase k, ∑ l ∈ (univ.erase k).erase j, c.P (D k j) (D k l) (cosl (D k j) (D k l) (D j l)) := by
    refine sum_congr rfl fun j hj => sum_congr rfl fun l hl => ?_
    have hj' : j ≠ k := ne_of_mem_erase hj
    have hl' : l ≠ k := ne_of_mem_erase (mem_of_mem_erase hl)
    rw [cos_arg_sub _ _ (sub_ne_zero.2 fun q => hj' (hinj q)) (sub_ne_zero.2 fun q => hl' (hinj q))]
    simp only [sub_sub_sub_cancel_right]
    rw [Dcomm j l]
  rw [hcs] at hc
  have hcred := hcr (univ.erase k) (fun j => e (D k j)) (e (D k (q k)))
    (he0 _ (Dpos _ _ (hqne k)) (D52 _ _)) (fun j hj => he0 _ (Dpos _ _ (ne_of_mem_erase hj)) (D52 _ _))
    (fun j hj => hq2 k j hj)
  have h1 : σ * ∑ j ∈ univ.erase k, (Kbar √(nsq (p j - p k)) - budget) ≤ ∑ j ∈ univ.erase k, g (D k j) := by
    rw [mul_sum]; exact sum_le_sum fun j hj => hg _ (Dpos _ _ (ne_of_mem_erase hj)) (D52 _ _)
  have h2 := he _ (Dpos _ _ (hqne k)) (D52 k (q k))
  simp only [Option.elim_some]
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_div] at hcred hc ⊢
  simp only [sum_sub_distrib] at h1
  have h2 : e (D k (q k)) ≤ σ * Ebar √(nsq (p (q k) - p k)) := h2
  linarith
end SigmaFourteen.PartB
