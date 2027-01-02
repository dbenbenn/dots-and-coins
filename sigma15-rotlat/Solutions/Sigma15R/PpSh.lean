import Solutions.Sigma15R.PpSg
/-! # Polynomial side: the local polynomial against the trigonometric polynomial -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.FarR.Pair.Pp
open Finset
open SigmaFifteen.Bes (WD)

theorem range_list {α R : Type} [Inhabited α] [AddCommMonoid R] (F : α → R) : ∀ L : List α, ∑ p ∈ range L.length, F L[p]! = (L.map F).sum
  | [] => by simp
  | x :: L => by rw [List.length_cons, sum_range_succ', List.map_cons, List.sum_cons, ← range_list F L, add_comm]; simp
theorem part_sum {R : Type} [AddCommMonoid R] (F : Gr → R) (n : ℕ) : ∀ gs : List Gr, (∀ g ∈ gs, g.a.natAbs < n) → ∑ a ∈ range n, ((fil gs a).map F).sum = (gs.map F).sum
  | [], _ => by simp [fil]
  | g :: gs, h => by
    have ih := part_sum F n gs fun x hx => h x (List.mem_cons_of_mem _ hx)
    have e : ∀ a, ((fil (g :: gs) a).map F).sum = (if g.a.natAbs = a then F g else 0) + ((fil gs a).map F).sum := fun a => by
      unfold fil; rw [List.filter_cons]; by_cases k : g.a.natAbs = a <;> simp [k]
    rw [sum_congr rfl fun a _ => e a, sum_add_distrib, ih, sum_ite_eq, if_pos (mem_range.2 (h g List.mem_cons_self)), List.map_cons, List.sum_cons]

theorem tau_neg (θ φ : ℝ) (k : ℕ) : tau (-θ) (-φ) k = starRingEnd ℂ (tau θ φ k) := by
  unfold tau; rw [map_mul, map_div₀, map_pow, map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring_nf

/-- the parts of a wave -/
def t1 (i1 : ℤ) (g : Gr) (i : ℕ) : ℂ := tau (Real.pi * g.a / 256) (Real.pi * g.a * ((2 * i1 + 1) / 256)) i
def t2 (i2 : ℤ) (g : Gr) (j : ℕ) : ℂ := tau (Real.pi * g.b / 512) (Real.pi * g.b * ((2 * i2 + 1) / 512)) j
theorem flip_re (hs J : ℕ) (i2 i1 : ℤ) (g : Gr) (k j i : ℕ) : (cj g (Vg hs J g k) * tb i2 g j * ta i1 g.a.natAbs i).re = (Vg hs J g k * t2 i2 g j * t1 i1 g i).re := by
  unfold cj tb sb ta t1 t2
  split_ifs with h
  · have e : (g.a.natAbs : ℝ) = -g.a := by rw [Nat.cast_natAbs, abs_of_neg h]; push_cast; rfl
    rw [e, show Real.pi * ((-g.b : ℤ) : ℝ) / 512 = -(Real.pi * g.b / 512) by push_cast; ring, show Real.pi * ((-g.b : ℤ) : ℝ) * ((2 * i2 + 1) / 512) = -(Real.pi * g.b * ((2 * i2 + 1) / 512)) by push_cast; ring,
      show Real.pi * (-(g.a : ℝ)) / 256 = -(Real.pi * g.a / 256) by ring, show Real.pi * (-(g.a : ℝ)) * ((2 * i1 + 1) / 256) = -(Real.pi * g.a * ((2 * i1 + 1) / 256)) by ring, tau_neg, tau_neg, ← map_mul, ← map_mul, Complex.conj_re]
  · have e : (g.a.natAbs : ℝ) = g.a := by rw [Nat.cast_natAbs, abs_of_nonneg (not_lt.1 h)]
    rw [e]

theorem re_list (l : List ℂ) : l.sum.re = (l.map Complex.re).sum := by induction l with | nil => simp | cons a l ih => simp [ih]
theorem Cf_eq {gs : List Gr} (h : ∀ g ∈ gs, g.ok = true) (hs J : ℕ) (i2 i1 : ℤ) (k j i : ℕ) : Cf hs J i2 i1 gs k j i = (gs.map fun g => (Vg hs J g k * t2 i2 g j * t1 i1 g i).re).sum := by
  have e : ∀ a, Rg hs J i2 (fil gs a) k j * ta i1 a i = ((fil gs a).map fun g => cj g (Vg hs J g k) * tb i2 g j * ta i1 g.a.natAbs i).sum := fun a => by
    unfold Rg; rw [range_list (fun g => cj g (Vg hs J g k) * tb i2 g j), ← List.sum_map_mul_right]
    congr 1; refine List.map_congr_left fun g hg => ?_
    have : g.a.natAbs = a := by simpa [fil] using (List.mem_filter.1 hg).2
    rw [this]
  unfold Cf; rw [sum_congr rfl fun a _ => e a, part_sum _ 49 gs fun g hg => by have := (ok_spec (h g hg)).2.1; omega, re_list, List.map_map]
  congr 1; exact List.map_congr_left fun g _ => flip_re hs J i2 i1 g k j i

/-! ### The error of the coefficients -/
def f1 (k j i : ℕ) : ℝ := (ti i + ep) * ((tj j + ep) * ep + ep * tk k) + ep * tk k * tj j
def f2 (k j i : ℕ) : ℝ := (ti i + ep) * (tj j + ep) * ((tk k + ep) * 61 * (4 / 5 / 2 ^ 32) + 3 / 4 / 2 ^ 30)
def f3 (_ _ i : ℕ) : ℝ := (ti i + ep) * 49 * (3 / 4 / 2 ^ 26) + 1 / 2 / 2 ^ 28
theorem E3_eq {gs : List Gr} (h : ∀ g ∈ gs, g.ok = true) (k j i : ℕ) : E3 gs k j i = (gs.map Ag).sum * f1 k j i + gs.length * f2 k j i + f3 k j i := by
  have h' : ∀ g ∈ gs, g.a.natAbs < 49 := fun g hg => by have := (ok_spec (h g hg)).2.1; omega
  have a1 : ∑ a ∈ range 49, ∑ p ∈ range (fil gs a).length, Ag (fil gs a)[p]! = (gs.map Ag).sum := by
    rw [sum_congr rfl fun a _ => range_list Ag _]; exact part_sum _ 49 gs h'
  have a2 : ∑ a ∈ range 49, ∑ p ∈ range (fil gs a).length, E1 (fil gs a)[p]! k = gs.length * ((tk k + ep) * (61 * (4 / 5 / 2 ^ 32)) + 3 / 4 / 2 ^ 30) + ep * (gs.map Ag).sum := by
    rw [sum_congr rfl fun a _ => range_list (fun g => E1 g k) _, part_sum _ 49 gs h']
    clear a1 h' h
    induction gs with
    | nil => simp
    | cons g gs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; unfold E1; push_cast; ring
  unfold E3 E2
  simp only [← sum_mul, sum_add_distrib, ← mul_sum, a1, a2, sum_const, card_range, nsmul_eq_mul]
  unfold f1 f2 f3; push_cast; ring

set_option maxHeartbeats 1000000 in
theorem c1 : T3 f1 ≤ 1504 / 1000 / 2 ^ 21 := by
  unfold T3 f1 ti tj tk ep; simp only [sum_range_succ, sum_range_zero, Nat.factorial]; norm_num
set_option maxHeartbeats 1000000 in
theorem c2 : T3 f2 ≤ 148 / 1000 / 2 ^ 21 := by
  unfold T3 f2 ti tj tk ep; simp only [sum_range_succ, sum_range_zero, Nat.factorial]; norm_num
set_option maxHeartbeats 1000000 in
theorem c3 : T3 f3 ≤ 67 / 2 ^ 21 := by
  unfold T3 f3 ti ep; simp only [sum_range_succ, sum_range_zero, Nat.factorial]; norm_num

theorem Ag_nn' (gs : List Gr) : 0 ≤ (gs.map Ag).sum := List.sum_nonneg fun x hx => by obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx; exact Ag_nn g
/-- **all coefficients together** -/
theorem E3_sum {gs : List Gr} (h : ∀ g ∈ gs, g.ok = true) : T3 (E3 gs) ≤ ((gs.map Ag).sum * (1504 / 1000) + gs.length * (148 / 1000) + 67) / 2 ^ 21 := by
  have e : E3 gs = fun k j i => (gs.map Ag).sum * f1 k j i + gs.length * f2 k j i + f3 k j i := by funext k j i; exact E3_eq h k j i
  rw [e, T3_add (f := fun k j i => (gs.map Ag).sum * f1 k j i + gs.length * f2 k j i) (g := f3), T3_add (f := fun k j i => (gs.map Ag).sum * f1 k j i) (g := fun k j i => gs.length * f2 k j i), T3_mul, T3_mul]
  have a := mul_le_mul_of_nonneg_left c1 (Ag_nn' gs); have b := mul_le_mul_of_nonneg_left c2 (Nat.cast_nonneg (α := ℝ) gs.length)
  refine (add_le_add (add_le_add a b) c3).trans (le_of_eq (by ring))
end SigmaFifteen.FarR.Pair.Pp
