import Solutions.Sigma15.SxSpec
import Mathlib.Data.Int.CardIntervalMod
/-!
# Part A: deposits in arrays
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Sx
open SigmaFifteen.Num (tat sgz)
open SigmaFifteen.NF (Fmt)

theorem bump_size (X : Array ℕ) (i x : ℕ) : (bump X i x).size = X.size := by simp [bump]
theorem bump_get {X : Array ℕ} {i : ℕ} (h : i < X.size) (x j : ℕ) : (((bump X i x)[j]! : ℕ) : ℤ) = X[j]! + if i = j then (x : ℤ) else 0 := by
  have e : (bump X i x)[j]! = X[j]! + if i = j then x else 0 := by
    unfold bump
    by_cases k : i = j
    · subst k; simp [h]
    · simp [k, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]
  rw [e]; push_cast; rfl
theorem mod_lt' {n : ℕ} (hn : 0 < n) (i : ℤ) : (i % n).toNat < n := by
  have h1 := Int.emod_nonneg i (show (n : ℤ) ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos i (show (0 : ℤ) < n by omega)
  omega
theorem tat_iff {n : ℕ} (hn : 0 < n) (p : ℕ) (i : ℤ) : tat n p i = if p % n = (i % n).toNat then 1 else 0 := by
  have h1 := Int.emod_nonneg i (show (n : ℤ) ≠ 0 by omega)
  have e : (n : ℤ) ∣ i - p ↔ p % n = (i % n).toNat := by
    rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero]
    have : ((p % n : ℕ) : ℤ) = (p : ℤ) % n := by push_cast; rfl
    omega
  unfold tat; simp only [e]
/-- deposit in the field `k` of a tile -/
theorem ent_bump {n : ℕ} (hn : 0 < n) {X : Array ℕ} (hX : X.size = 12 * n + 2) {k k' : ℕ} (hk : k < 12) (hk' : k' < 12) (p x : ℕ) (i : ℤ) :
    ent n (bump X (12 * (p % n) + k) x) i k' = ent n X i k' + if k = k' then x * tat n p i else 0 := by
  have h1 := Nat.mod_lt p hn
  unfold ent
  rw [bump_get (by omega), tat_iff hn]
  congr 1
  by_cases e : k = k'
  · subst e; by_cases e' : p % n = (i % n).toNat
    · simp [e']
    · have : ¬ 12 * (p % n) + k = 12 * (i % n).toNat + k := by omega
      simp [e']
  · have : ¬ 12 * (p % n) + k = 12 * (i % n).toNat + k' := by omega
    simp [e, this]
theorem ent_top {n : ℕ} (hn : 0 < n) {X : Array ℕ} (hX : X.size = 12 * n + 2) {k k' : ℕ} (hk : k < 2) (hk' : k' < 12) (x : ℕ) (i : ℤ) :
    ent n (bump X (12 * n + k) x) i k' = ent n X i k' := by
  have h1 := mod_lt' hn i
  unfold ent
  rw [bump_get (by omega), if_neg (by omega), add_zero]
/-- the full tiles after the tile `r` -/
def rsum (n : ℕ) (X : Array ℕ) (r : ℕ) : ℤ := (∑ t ∈ Finset.Ioo r n, ((X[12 * t + 10]! : ℤ) - X[12 * t + 11]!)) + (X[12 * n]! - X[12 * n + 1]!)
theorem rsum_low {n : ℕ} (hn : 0 < n) {X : Array ℕ} (hX : X.size = 12 * n + 2) {k : ℕ} (hk : k < 10) (p x r : ℕ) : rsum n (bump X (12 * (p % n) + k) x) r = rsum n X r := by
  have h1 := Nat.mod_lt p hn
  unfold rsum
  rw [bump_get (by omega), bump_get (by omega), if_neg (by omega), if_neg (by omega)]
  congr 1
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [bump_get (by omega), bump_get (by omega), if_neg (by omega), if_neg (by omega)]; ring
theorem rsum_run {n : ℕ} (hn : 0 < n) {X : Array ℕ} (hX : X.size = 12 * n + 2) (b : Bool) (p x r : ℕ) :
    rsum n (bump X (12 * (p % n) + if b then 10 else 11) x) r = rsum n X r + if r < p % n then sgz b * x else 0 := by
  have h1 := Nat.mod_lt p hn
  have hb : ∃ o, o = (if b then 10 else 11) ∧ 10 ≤ o ∧ o < 12 := ⟨_, rfl, by cases b <;> simp⟩
  obtain ⟨o, ho, hb, hb'⟩ := hb
  rw [← ho]
  unfold rsum
  rw [bump_get (by omega), bump_get (by omega), if_neg (by omega), if_neg (by omega)]
  have e : ∀ t ∈ Finset.Ioo r n, (((bump X (12 * (p % n) + o) x)[12 * t + 10]! : ℕ) : ℤ) - ((bump X (12 * (p % n) + o) x)[12 * t + 11]! : ℕ) =
      ((X[12 * t + 10]! : ℤ) - X[12 * t + 11]!) + if p % n = t then sgz b * x else 0 := fun t _ => by
    rw [bump_get (by omega), bump_get (by omega)]
    by_cases k : p % n = t
    · subst k; subst ho; cases b <;> simp [sgz] <;> ring
    · rw [if_neg (by omega), if_neg (by omega), if_neg k]; ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp only [Finset.mem_Ioo, h1, and_true]; ring
theorem rsum_top {n : ℕ} {X : Array ℕ} (hX : X.size = 12 * n + 2) (b : Bool) (x r : ℕ) : rsum n (bump X (12 * n + if b then 0 else 1) x) r = rsum n X r + sgz b * x := by
  have hb : (if b then 0 else 1) < 2 := by cases b <;> simp
  unfold rsum
  have e : ∀ t ∈ Finset.Ioo r n, (((bump X (12 * n + if b then 0 else 1) x)[12 * t + 10]! : ℕ) : ℤ) - ((bump X (12 * n + if b then 0 else 1) x)[12 * t + 11]! : ℕ) =
      ((X[12 * t + 10]! : ℤ) - X[12 * t + 11]!) := fun t ht => by
    rw [Finset.mem_Ioo] at ht
    rw [bump_get (by omega), bump_get (by omega), if_neg (by omega), if_neg (by omega)]; ring
  rw [Finset.sum_congr rfl e, bump_get (by omega), bump_get (by omega)]
  cases b <;> simp [sgz] <;> ring
theorem runs_eq {n : ℕ} (hn : 0 < n) (p : ℕ) (i : ℤ) : NF.runs n p i = (p / n : ℕ) + if (i % n).toNat < p % n then 1 else 0 := by
  have h1 := mod_lt' hn i
  have h := Nat.count_modEq_card p hn (i % n).toNat
  rw [Nat.mod_eq_of_lt h1, Nat.count_eq_card_filter_range] at h
  unfold NF.runs
  have e : ∀ j ∈ Finset.range p, tat n j i = if j ≡ (i % n).toNat [MOD n] then 1 else 0 := fun j _ => by
    have e : j % n = (i % n).toNat ↔ j ≡ (i % n).toNat [MOD n] := by unfold Nat.ModEq; rw [Nat.mod_eq_of_lt h1]
    rw [tat_iff hn]; simp only [e]
  rw [Finset.sum_congr rfl e, Finset.sum_boole, h]; push_cast; rfl
end SigmaFifteen.Sx
