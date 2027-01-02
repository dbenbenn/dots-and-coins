import Solutions.Sigma14.PartB13
import Mathlib.Algebra.Order.Ring.GeomSum
/-! Part B14: the lanes of the side tables. -/
namespace SigmaFourteen.PartB
open Finset

abbrev ZZ : ℕ := 2 ^ 72
/-- lane `i` of a side table -/
def dl (V i : ℕ) : ℕ := V / ZZ ^ i % ZZ
theorem dl_lt (V i : ℕ) : dl V i < ZZ := Nat.mod_lt _ (by norm_num)

theorem pkg_const (X n c : ℕ) : pkg X n (fun _ => c) = c * ∑ i ∈ range n, X ^ i := by simp only [pkg, mul_sum]

theorem ones_eq (n : ℕ) : ones n = pkg ZZ (2 * n) (fun _ => 1) := by
  unfold ones
  change ((1 <<< (144 * n)) - 1) / 4722366482869645213695 = _
  rw [shl, one_mul, pkg_const, one_mul, Nat.geomSum_eq (by norm_num)]
  congr 1
  rw [← pow_mul]; congr 2; ring

theorem sub_eq (v z n : ℕ) : sub v z n = pkg ZZ (2 * n) (fun i => dl v (2 * z + i)) := by
  unfold sub
  change Nat.land (v >>> (144 * z)) ((1 <<< (144 * n)) - 1) = _
  rw [shl, one_mul, land_mask, shr]
  have hlt : v / 2 ^ (144 * z) % 2 ^ (144 * n) < ZZ ^ (2 * n) := by
    rw [← pow_mul, show 72 * (2 * n) = 144 * n by ring]; exact Nat.mod_lt _ (by positivity)
  rw [sum_digits (X := ZZ) (by norm_num) _ _ hlt]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  congr 1
  unfold dl
  have e1 : (2:ℕ) ^ (144 * n) = ZZ ^ i * (ZZ * ZZ ^ (2 * n - i - 1)) := by
    rw [← pow_succ', ← pow_add, ← pow_mul]; congr 1; omega
  have e2 : (2:ℕ) ^ (144 * z) * ZZ ^ i = ZZ ^ (2 * z + i) := by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  rw [e1, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, e2, Nat.mod_mul_right_mod]

theorem dl_pkg {n : ℕ} (q : ℕ → ℕ) {i : ℕ} (hi : i < n) (h : ∀ j ≤ i, q j < ZZ) : dl (pkg ZZ n q) i = q i := digit_sum (by norm_num) q n i hi h

theorem lane2_sound {n : ℕ} {q r : ℕ → ℕ} (hq : ∀ i < n, q i < 2 ^ 71) (hr : ∀ i < n, r i < 2 ^ 71)
    (h : lane2 (pkg ZZ n q) (pkg ZZ n r) (pkg ZZ n (fun _ => 2 ^ 71)) = true) : ∀ i < n, q i ≤ r i := by
  intro i hi
  have h := Nat.eq_of_beq_eq_true h
  change (pkg ZZ n r + pkg ZZ n (fun _ => 2 ^ 71) - pkg ZZ n q) &&& _ = _ at h
  rw [pk_add, pk_sub _ _ (fun j hj => by have := hq j hj; omega)] at h
  set f : ℕ → ℕ := fun j => r j + 2 ^ 71 - q j with hf
  have hb : ∀ g : ℕ → ℕ, (∀ j < n, g j < ZZ) → (pkg ZZ n g).testBit (72 * i + 71) = (g i).testBit 71 := by
    intro g hg
    have := dl_pkg g hi (fun j hj => hg j (by omega))
    unfold dl at this
    rw [← this, ← pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    simp [add_comm]
  have h1 := hb f (fun j hj => by have := hr j hj; have := hq j hj; simp only [hf]; norm_num at *; omega)
  have h2 := hb (fun _ => 2 ^ 71) (fun j _ => by norm_num)
  have h3 := congrArg (fun x => x.testBit (72 * i + 71)) h
  simp only [Nat.testBit_and, h1, h2, Nat.testBit_two_pow_self, Bool.and_true] at h3
  have h4 := Nat.ge_two_pow_of_testBit h3
  simp only [hf] at h4
  omega

/-- the check of one side: `l` and `r` the slope and the bound -/
theorem lane_sound {S B P z n c r l : ℕ} (hS : ∀ i, dl S i < 2 ^ 60) (hB : ∀ i, dl B i < 2 ^ 58) (hP : ∀ i, dl P i ≤ 1482910)
    (hc : c ≤ 3) (hl : l < 2 ^ 48) (hr : r < 2 ^ 70)
    (h : lane (sub S z n + c * sub B z n) (sub P z n) r l (ones n) = true) :
    ∀ i < 2 * n, dl S (2 * z + i) + c * dl B (2 * z + i) + 2 * l * dl P (2 * z + i) ≤ r + 2 * BL * dl P (2 * z + i) := by
  unfold lane at h
  change lane2 (sub S z n + c * sub B z n + 2 * l * sub P z n) (r * ones n + 2 * BL * sub P z n) (ones n <<< 71) = true at h
  have eo : ones n <<< 71 = pkg ZZ (2 * n) (fun _ => 2 ^ 71) := by rw [shl, ones_eq, mul_comm, pk_mul]; simp only [mul_one]
  rw [eo, sub_eq, sub_eq, sub_eq, ones_eq, pk_mul, pk_mul, pk_mul, pk_mul, pk_add, pk_add, pk_add] at h
  have := lane2_sound (fun i _ => ?_) (fun i _ => ?_) h
  · intro i hi; have := this i hi; simpa using this
  · have h1 := hS (2 * z + i); have h2 := hB (2 * z + i); have h3 := hP (2 * z + i)
    have h4 : c * dl B (2 * z + i) ≤ 3 * 2 ^ 58 := Nat.mul_le_mul hc h2.le
    have h5 : 2 * l * dl P (2 * z + i) ≤ 2 * 2 ^ 48 * 1482910 := Nat.mul_le_mul (by omega) h3
    omega
  · have h3 := hP (2 * z + i)
    have h5 : 2 * BL * dl P (2 * z + i) ≤ 2 * BL * 1482910 := Nat.mul_le_mul_left _ h3
    simp only [mul_one]
    have : 2 * BL * 1482910 < 2 ^ 70 := by unfold BL; norm_num
    omega

theorem qlo_eq (P z n : ℕ) (hn : 0 < n) : qlo (sub P z n) = dl P (2 * z) := by
  unfold qlo
  rw [sub_eq, show (nat_lit 4722366482869645213695 : ℕ) = 2 ^ 72 - 1 by norm_num, land_mask]
  have := dl_pkg (n := 2 * n) (fun i => dl P (2 * z + i)) (i := 0) (by omega) (fun j _ => dl_lt _ _)
  unfold dl at this ⊢
  simp only [pow_zero, Nat.div_one, add_zero] at this
  exact this
theorem qhi_eq (P z n : ℕ) (hn : 0 < n) : qhi (sub P z n) n = dl P (2 * (z + n - 1) + 1) := by
  unfold qhi
  change sub P z n >>> (144 * n - 72) = _
  rw [sub_eq, shr]
  have h1 := dl_pkg (n := 2 * n) (fun i => dl P (2 * z + i)) (i := 2 * n - 1) (by omega) (fun j _ => dl_lt _ _)
  have h2 := sum_lt_pow (X := ZZ) (by norm_num) (fun i => dl P (2 * z + i)) (2 * n) (fun j _ => dl_lt _ _)
  have e : (2:ℕ) ^ (144 * n - 72) = ZZ ^ (2 * n - 1) := by rw [← pow_mul]; congr 1; omega
  rw [e]
  rw [show 2 * (z + n - 1) + 1 = 2 * z + (2 * n - 1) by omega]
  rw [← h1]
  unfold dl
  refine (Nat.mod_eq_of_lt ?_).symm
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_succ', show 2 * n - 1 + 1 = 2 * n by omega]
  exact h2
end SigmaFourteen.PartB
