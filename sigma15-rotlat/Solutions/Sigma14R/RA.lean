import Solutions.Sigma14.PartB1
/-! The averaged inequality without a bound on the diameter: one turned and shifted copy of the packing for any fourteen points. -/
namespace SigmaFourteen.Rotlat
open MeasureTheory PartA3 PartA2

/-- For any fourteen points some choice of one partner per point makes the averaged sum negative. -/
def NegAll : Prop :=
  ∀ p : Fin 14 → PQ, Function.Injective p →
    ∃ o : Fin 14 → Option (Fin 14), (∀ k, ∀ j ∈ o k, j ≠ k) ∧
      ∑ k, (∑ j ∈ Finset.univ.erase k, (Kbar √(nsq (p j - p k)) - budget) -
        ((o k).elim 0 fun j => Ebar √(nsq (p j - p k)))) < 0

theorem one_copy (hF : NegAll) (p : Fin 14 → PQ) (hinj : Function.Injective p) :
    ∃ (α : ℝ) (u : PQ), ∀ k, ∃ i j : ℤ, nsq (rot α (p k) - u - latPt i j) < 1 := by
  by_contra hno
  obtain ⟨o, ho, hneg⟩ := hF p hinj
  have hav := averaged (by norm_num) p hno o ho
  have hcore : volume.real Core = 13 * budget + 13 / 7 := by unfold budget; ring
  have hcard : ∀ k : Fin 14, ((Finset.univ.erase k).card : ℝ) = 13 := fun k => by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; norm_num
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, Finset.card_univ,
    Fintype.card_fin] at hneg
  rw [hcore] at hav
  push_cast at hav hneg
  linarith

end SigmaFourteen.Rotlat
namespace SigmaFourteen.PartB
open Finset Rotlat

/-- **Reduction to sorted triangles.** -/
theorem negAll_of_triangles (σ : ℝ) (hσ : 0 < σ) (c : Cert) (hNM : 0 < c.NM) (A B g e : ℝ → ℝ) (hcr : Credit A B)
    (hg : ∀ r, 0 < r → σ * (Kbar r - budget) ≤ g r) (he0 : ∀ r, 0 < r → 0 ≤ e r)
    (he : ∀ r, 0 < r → e r ≤ σ * Ebar r)
    (h : ∀ x y z : ℝ, 0 < z → z ≤ y → y ≤ x → x ≤ y + z → Phi c A B g e x y z < 0) : NegAll := by
  intro p hinj
  -- all triangles
  have hall : ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → x ≤ y + z → y ≤ x + z → z ≤ x + y →
      Phi c A B g e x y z < 0 := by
    intro x y z hx hy hz t1 t2 t3
    rcases le_total x y with a | a <;> rcases le_total y z with b | b <;> rcases le_total x z with d | d
    · rw [Phi_swap12, Phi_swap23, Phi_swap12]; exact h z y x hx a b (by linarith)
    · have : x = z := by linarith
      have : x = y := by linarith
      rw [Phi_swap12, Phi_swap23, Phi_swap12]; exact h z y x hx a b (by linarith)
    · rw [Phi_swap12, Phi_swap23]; exact h y z x hx d b (by linarith)
    · rw [Phi_swap12]; exact h y x z hz d a (by linarith)
    · rw [Phi_swap23, Phi_swap12]; exact h z x y hy a d (by linarith)
    · rw [Phi_swap23]; exact h x z y hy b d (by linarith)
    · have : x = z := by linarith
      exact h x y z hz b a (by linarith)
    · exact h x y z hz b a (by linarith)
  set D : Fin 14 → Fin 14 → ℝ := fun k j => √(nsq (p j - p k)) with hD
  have Dcomm : ∀ k j, D k j = D j k := fun k j => by simp only [hD]; rw [PartA3.nsq_neg_sub]
  have Dpos : ∀ k j, j ≠ k → 0 < D k j := fun k j hjk =>
    Real.sqrt_pos.2 (PartA3.nsq_pos (sub_ne_zero.2 fun q => hjk (hinj q)))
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
      have := hall (D a b) (D a d) (D b d) (Dpos _ _ hba) (Dpos _ _ hda) (Dpos _ _ hdb)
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
    (he0 _ (Dpos _ _ (hqne k))) (fun j hj => he0 _ (Dpos _ _ (ne_of_mem_erase hj)))
    (fun j hj => hq2 k j hj)
  have h1 : σ * ∑ j ∈ univ.erase k, (Kbar √(nsq (p j - p k)) - budget) ≤ ∑ j ∈ univ.erase k, g (D k j) := by
    rw [mul_sum]; exact sum_le_sum fun j hj => hg _ (Dpos _ _ (ne_of_mem_erase hj))
  have h2 := he _ (Dpos _ _ (hqne k))
  simp only [Option.elim_some]
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_div] at hcred hc ⊢
  simp only [sum_sub_distrib] at h1
  have h2 : e (D k (q k)) ≤ σ * Ebar √(nsq (p (q k) - p k)) := h2
  linarith
end SigmaFourteen.PartB
