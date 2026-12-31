import Solutions.Sigma14.PartA2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
/-! Part A3: the averaged inequality for fourteen points contradicts a negative sum over the points. -/
namespace SigmaFourteen.PartA3
open MeasureTheory PartA2

theorem nsq_neg_sub (x y : PQ) : nsq (x - y) = nsq (y - x) := by
  simp only [nsq, Prod.fst_sub, Prod.snd_sub]; ring

theorem nsq_pos {x : PQ} (h : x ≠ 0) : 0 < nsq x := by
  have h0 : x.1 ≠ 0 ∨ x.2 ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h (Prod.ext hc.1 hc.2)
  unfold nsq
  rcases h0 with h1 | h1 <;> positivity

/-- For fourteen points of diameter at most `52` some choice of one partner per point makes the averaged sum negative. -/
def Neg : Prop :=
  ∀ p : Fin 14 → PQ, Function.Injective p → (∀ j k, nsq (p j - p k) ≤ 52 ^ 2) →
    ∃ o : Fin 14 → Option (Fin 14), (∀ k, ∀ j ∈ o k, j ≠ k) ∧
      ∑ k, (∑ j ∈ Finset.univ.erase k, (Kbar √(nsq (p j - p k)) - budget) -
        ((o k).elim 0 fun j => Ebar √(nsq (p j - p k)))) < 0

theorem small_diameter (hF : Neg) (p : Fin 14 → PQ) (hinj : Function.Injective p)
    (hd : ∀ j k, nsq (p j - p k) ≤ 52 ^ 2) :
    ∃ (α : ℝ) (u : PQ), ∀ k, ∃ i j : ℤ, nsq (rot α (p k) - u - latPt i j) < 1 := by
  by_contra hno
  obtain ⟨o, ho, hneg⟩ := hF p hinj hd
  have hav := averaged (by norm_num) p hno o ho
  have hcore : volume.real Core = 13 * budget + 13 / 7 := by unfold budget; ring
  have hcard : ∀ k : Fin 14, ((Finset.univ.erase k).card : ℝ) = 13 := fun k => by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; norm_num
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, Finset.card_univ,
    Fintype.card_fin] at hneg
  rw [hcore] at hav
  push_cast at hav hneg
  linarith

end SigmaFourteen.PartA3
