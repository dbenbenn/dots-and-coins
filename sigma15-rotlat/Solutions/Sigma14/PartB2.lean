import Solutions.Sigma14.PartB1
/-! Part B2: layered weights give a credit. -/
namespace SigmaFourteen.PartB
open Finset

/-- the part of `x` in the layer `[a, a + w]` -/
noncomputable def cl (a w x : ℝ) : ℝ := min (max (x - a) 0) w

theorem cl_nonneg {a w : ℝ} (hw : 0 ≤ w) (x : ℝ) : 0 ≤ cl a w x := le_min (le_max_right _ _) hw
theorem cl_le (a w x : ℝ) : cl a w x ≤ w := min_le_right _ _
theorem cl_mono (a w : ℝ) : Monotone (cl a w) := fun x y h =>
  min_le_min_right _ (max_le_max_right _ (by linarith))

theorem layer_t {ι : Type*} [DecidableEq ι] (s : Finset ι) (u : ι → ℝ) (M a w : ℝ) (hw : 0 < w)
    (hM : ∀ j ∈ s, u j ≤ M) (t : ℕ) (ht : 0 < t) :
    2 / ((t : ℝ) + 1) * ∑ j ∈ s, cl a w (u j) -
      1 / ((t : ℝ) * (t + 1)) * ∑ j ∈ s, ∑ l ∈ s.erase j, cl a w (min (u j) (u l)) ≤ cl a w M := by
  have tp : (0 : ℝ) < t := by exact_mod_cast ht
  have h := layer s (fun j => cl a w (u j) / w) (fun j _ => div_nonneg (cl_nonneg hw.le _) hw.le)
    (fun j _ => (div_le_one hw).2 (cl_le _ _ _)) (cl a w M / w) (div_nonneg (cl_nonneg hw.le _) hw.le)
    ((div_le_one hw).2 (cl_le _ _ _)) (fun j hj => div_le_div_of_nonneg_right (cl_mono a w (hM j hj)) hw.le) t
  have e : ∀ x y : ℝ, min (cl a w x / w) (cl a w y / w) = cl a w (min x y) / w := fun x y => by
    rw [(cl_mono a w).map_min, min_div_div_right hw.le]
  simp only [e, ← sum_div] at h
  have e2 : 2 / ((t : ℝ) + 1) * ∑ j ∈ s, cl a w (u j) -
      1 / ((t : ℝ) * (t + 1)) * ∑ j ∈ s, ∑ l ∈ s.erase j, cl a w (min (u j) (u l)) =
      (2 * (t : ℝ) * ((∑ j ∈ s, cl a w (u j)) / w) - (∑ j ∈ s, ∑ l ∈ s.erase j, cl a w (min (u j) (u l))) / w) *
        (w / (t * (t + 1))) := by
    field_simp
  rw [e2]
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans (le_of_eq ?_)
  field_simp

/-- Layers `[E k, E (k + 1)]`, `k < K`, with weights `lam k t` of the parameter `t + 1`. -/
structure Lay where
  /-- number of layers -/
  K : ℕ
  /-- number of parameters -/
  nt : ℕ
  /-- thresholds -/
  E : ℕ → ℝ
  /-- weights -/
  lam : ℕ → ℕ → ℝ

namespace Lay
variable (y : Lay)
noncomputable def al (k : ℕ) : ℝ := ∑ t ∈ range y.nt, y.lam k t * (2 / ((t : ℝ) + 2))
noncomputable def be (k : ℕ) : ℝ := ∑ t ∈ range y.nt, y.lam k t * (2 / (((t : ℝ) + 1) * (t + 2)))
noncomputable def A (x : ℝ) : ℝ := ∑ k ∈ range y.K, y.al k * cl (y.E k) (y.E (k + 1) - y.E k) x
noncomputable def B (x : ℝ) : ℝ := ∑ k ∈ range y.K, y.be k * cl (y.E k) (y.E (k + 1) - y.E k) x

theorem sum_cl (h0 : 0 ≤ y.E 0) (hE : ∀ k < y.K, y.E k < y.E (k + 1)) (M : ℝ) (hM : 0 ≤ M) :
    ∑ k ∈ range y.K, cl (y.E k) (y.E (k + 1) - y.E k) M ≤ M := by
  have : ∀ n ≤ y.K, ∑ k ∈ range n, cl (y.E k) (y.E (k + 1) - y.E k) M ≤ max (min M (y.E n) - y.E 0) 0 ∧ y.E 0 ≤ y.E n := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      obtain ⟨i1, i2⟩ := ih (by omega)
      have hh := hE n (by omega)
      refine ⟨?_, by linarith⟩
      rw [sum_range_succ]
      refine (add_le_add_left i1 _).trans ?_
      unfold cl
      rcases le_total M (y.E n) with a | a
      · rw [min_eq_left a, min_eq_left (a.trans hh.le), max_eq_right (by linarith : M - y.E n ≤ 0),
          min_eq_left (by linarith : (0 : ℝ) ≤ y.E (n + 1) - y.E n)]; simp
      · rw [min_eq_right a, max_eq_left (by linarith : (0 : ℝ) ≤ M - y.E n), max_eq_left (by linarith)]
        rcases le_total M (y.E (n + 1)) with b | b
        · rw [min_eq_left b, min_eq_left (by linarith), max_eq_left (by linarith)]; linarith
        · rw [min_eq_right b, min_eq_right (by linarith), max_eq_left (by linarith)]; linarith
  refine (this y.K le_rfl).1.trans (max_le ?_ hM)
  linarith [min_le_left M (y.E y.K)]

theorem credit (h0 : 0 ≤ y.E 0) (hE : ∀ k < y.K, y.E k < y.E (k + 1)) (hl : ∀ k < y.K, ∀ t < y.nt, 0 ≤ y.lam k t)
    (h1 : ∀ k < y.K, ∑ t ∈ range y.nt, y.lam k t = 1) : Credit y.A y.B := by
  intro s u M hM _ hu
  refine le_trans ?_ (y.sum_cl h0 hE M hM)
  have e1 : ∑ j ∈ s, y.A (u j) = ∑ k ∈ range y.K, y.al k * ∑ j ∈ s, cl (y.E k) (y.E (k + 1) - y.E k) (u j) := by
    unfold A; rw [sum_comm]; simp only [mul_sum]
  have e2 : ∑ j ∈ s, ∑ l ∈ s.erase j, y.B (min (u j) (u l)) =
      ∑ k ∈ range y.K, y.be k * ∑ j ∈ s, ∑ l ∈ s.erase j, cl (y.E k) (y.E (k + 1) - y.E k) (min (u j) (u l)) := by
    unfold B
    rw [sum_congr rfl fun j _ => sum_comm, sum_comm]; simp only [mul_sum]
  rw [e1, e2, sum_div, ← sum_sub_distrib]
  refine sum_le_sum fun k hk => ?_
  have hk' := mem_range.1 hk
  set S1 := ∑ j ∈ s, cl (y.E k) (y.E (k + 1) - y.E k) (u j)
  set S2 := ∑ j ∈ s, ∑ l ∈ s.erase j, cl (y.E k) (y.E (k + 1) - y.E k) (min (u j) (u l))
  have hw : 0 < y.E (k + 1) - y.E k := sub_pos.2 (hE k hk')
  have g : ∑ t ∈ range y.nt, y.lam k t * (2 / ((t : ℝ) + 2) * S1 - 1 / (((t : ℝ) + 1) * (t + 2)) * S2) ≤
      ∑ t ∈ range y.nt, y.lam k t * cl (y.E k) (y.E (k + 1) - y.E k) M := by
    refine sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ?_ (hl k hk' t (mem_range.1 ht))
    have := layer_t s u M (y.E k) _ hw hu (t + 1) (Nat.succ_pos _)
    push_cast at this
    have c1 : (t : ℝ) + 1 + 1 = t + 2 := by ring
    rw [c1] at this; exact this
  rw [← sum_mul, h1 k hk', one_mul] at g
  refine le_trans (le_of_eq ?_) g
  unfold al be
  rw [sum_mul, sum_mul, sum_div, ← sum_sub_distrib]
  refine sum_congr rfl fun t _ => ?_
  ring
end Lay
end SigmaFourteen.PartB
