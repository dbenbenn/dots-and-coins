import Solutions.Sigma15.PrDef
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.GCD
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
/-!
# The compiled checker for pairs: the transform is a cyclic correlation
-/
set_option autoImplicit false
namespace SigmaFifteen.Pr
open Finset

/-! ### Loops -/
theorem tabGo_spec {α : Type} (f : ℕ → α) : ∀ (k i : ℕ) (a : Array α), (tabGo f k i a).size = a.size + k ∧
    ∀ j d, (tabGo f k i a).getD j d = if j < a.size then a.getD j d else if j < a.size + k then f (i + (j - a.size)) else d
  | 0, i, a => ⟨rfl, fun j d => by
      by_cases h : j < a.size
      · simp [tabGo, h]
      · simp [tabGo, Array.getD, h]⟩
  | k + 1, i, a => by
    obtain ⟨h1, h2⟩ := tabGo_spec f k (i + 1) (a.push (f i))
    refine ⟨by rw [tabGo, h1, Array.size_push]; omega, fun j d => ?_⟩
    have hs : (a.push (f i)).size = a.size + 1 := Array.size_push ..
    rw [tabGo, h2]
    rcases lt_trichotomy j a.size with h | h | h
    · rw [if_pos (show j < (a.push (f i)).size by omega), if_pos h]; simp [Array.getD, h, Nat.lt_succ_of_lt h, Array.getElem_push_lt h]
    · subst h; simp [Array.getD]
    · rw [if_neg (show ¬j < (a.push (f i)).size by omega), if_neg (show ¬j < a.size by omega)]
      split_ifs <;> first | rfl | omega | (congr 1; omega)
theorem tab_getD {α : Type} (n : ℕ) (f : ℕ → α) (j : ℕ) (d : α) : (tab n f).getD j d = if j < n then f j else d := by
  have := (tabGo_spec f n 0 (Array.mkEmpty n)).2 j d
  simpa [tab] using this
theorem tab_lt {α : Type} {n : ℕ} (f : ℕ → α) {j : ℕ} (d : α) (h : j < n) : (tab n f).getD j d = f j := by rw [tab_getD, if_pos h]
theorem allGo_iff (f : ℕ → Bool) : ∀ k i, allGo f k i = true ↔ ∀ j < k, f (i + j) = true
  | 0, i => by simp [allGo]
  | k + 1, i => by
    rw [allGo, Bool.and_eq_true, allGo_iff f k (i + 1)]
    constructor
    · rintro ⟨h0, h⟩ (_ | j) hj
      · exact h0
      · have := h j (by omega); rwa [show i + 1 + j = i + (j + 1) by omega] at this
    · intro h
      exact ⟨h 0 (by omega), fun j hj => by have := h (j + 1) (by omega); rwa [show i + 1 + j = i + (j + 1) by omega]⟩
theorem allLt_iff {n : ℕ} {f : ℕ → Bool} : allLt n f = true ↔ ∀ j < n, f j = true := by simp [allLt, allGo_iff]
theorem sumLt_eq (n : ℕ) (f : ℕ → ℤ) : sumLt n f = ∑ i ∈ range n, f i := by
  have : ∀ k i s, sumGo f k i s = s + ∑ j ∈ range k, f (i + j) := by
    intro k; induction k with
    | zero => intro i s; simp [sumGo]
    | succ k ih => intro i s; rw [sumGo, ih, sum_range_succ']; simp only [add_zero, Nat.add_assoc, Nat.add_comm 1]; ring
  simp [sumLt, this]
theorem maxLt_spec (n : ℕ) (f : ℕ → ℤ) (s : ℤ) : s ≤ maxLt n f s ∧ ∀ i < n, f i ≤ maxLt n f s := by
  have : ∀ k i s, s ≤ maxGo f k i s ∧ ∀ j < k, f (i + j) ≤ maxGo f k i s := by
    intro k; induction k with
    | zero => intro i s; simp [maxGo]
    | succ k ih =>
      intro i s
      obtain ⟨h1, h2⟩ := ih (i + 1) (max s (f i))
      refine ⟨(le_max_left _ _).trans h1, fun j hj => ?_⟩
      rcases j with _ | j
      · exact (le_max_right _ _).trans h1
      · have := h2 j (by omega); rwa [show i + 1 + j = i + (j + 1) by omega] at this
  simpa [maxLt] using this n 0 s

/-! ### The transform over a ring -/
section ring
variable {R : Type*} [CommRing R]
/-- one step -/
def SF (l : ℕ) (z a : ℕ → R) (i : ℕ) : R := if i / l % 2 = 0 then a i + z (i / l / 2) * a (i + l) else a (i - l) - z (i / l / 2) * a i
def SI (l : ℕ) (y a : ℕ → R) (i : ℕ) : R := if i / l % 2 = 0 then a i + a (i + l) else y (i / l / 2) * (a (i - l) - a i)
def FW (z : ℕ → R) : ℕ → (ℕ → R) → ℕ → R
  | 0, a => a
  | k + 1, a => FW z k (SF (2 ^ k) z a)
def BW (y : ℕ → R) : ℕ → (ℕ → R) → ℕ → R
  | 0, a => a
  | k + 1, a => SI (2 ^ k) y (BW y k a)
/-- the root of block `b` after `L` steps -/
def rt (z : ℕ → R) : ℕ → ℕ → R
  | 0, _ => 1
  | _ + 1, b => if b % 2 = 0 then z (b / 2) else -z (b / 2)

theorem idx {l i n : ℕ} (hl : 0 < l) (hi : i < n) (hn : 2 * l ∣ n) : (i / l % 2 = 0 → i + l < n) ∧ i / l / 2 < n / l / 2 := by
  obtain ⟨c, rfl⟩ := hn
  have e : 2 * l * c / l / 2 = c := by rw [show 2 * l * c = (2 * c) * l by ring, Nat.mul_div_cancel _ hl]; simp
  have h1 : i / l < 2 * c := Nat.div_lt_of_lt_mul (by rw [show l * (2 * c) = 2 * l * c by ring]; exact hi)
  refine ⟨fun h => ?_, by rw [e]; omega⟩
  have h2 : i / l + 1 < 2 * c := by omega
  have h3 := Nat.lt_div_mul_add (a := i) hl
  have h4 : (i / l + 2) * l ≤ 2 * c * l := Nat.mul_le_mul_right _ h2
  nlinarith

theorem SF_congr {l n : ℕ} (hl : 0 < l) (hn : 2 * l ∣ n) (z : ℕ → R) {a b : ℕ → R} (h : ∀ i < n, a i = b i) : ∀ i < n, SF l z a i = SF l z b i := by
  intro i hi
  unfold SF
  split_ifs with e
  · rw [h i hi, h _ ((idx hl hi hn).1 e)]
  · rw [h i hi, h _ (by omega)]
theorem SI_congr {l n : ℕ} (hl : 0 < l) (hn : 2 * l ∣ n) (z : ℕ → R) {a b : ℕ → R} (h : ∀ i < n, a i = b i) : ∀ i < n, SI l z a i = SI l z b i := by
  intro i hi
  unfold SI
  split_ifs with e
  · rw [h i hi, h _ ((idx hl hi hn).1 e)]
  · rw [h i hi, h _ (by omega)]
theorem BW_congr {n : ℕ} (y : ℕ → R) : ∀ (k : ℕ), 2 ^ k ∣ n → ∀ {a b : ℕ → R}, (∀ i < n, a i = b i) → ∀ i < n, BW y k a i = BW y k b i
  | 0, _, _, _, h => h
  | k + 1, hn, _, _, h => SI_congr (by positivity) (by rwa [pow_succ'] at hn) y (BW_congr y k ((Dvd.intro_left _ (pow_succ' 2 k).symm).trans hn) h)
theorem SI_SF {l n : ℕ} (hl : 0 < l) (hn : 2 * l ∣ n) {z y : ℕ → R} (hz : ∀ b < n / l / 2, y b * z b = 1) (a : ℕ → R) : ∀ i < n, SI l y (SF l z a) i = 2 * a i := by
  intro i hi
  have hb := hz _ (idx hl hi hn).2
  have e1 : (i + l) / l = i / l + 1 := Nat.add_div_right _ hl
  by_cases h : i / l % 2 = 0
  · have o : SI l y (SF l z a) i = SF l z a i + SF l z a (i + l) := by unfold SI; rw [if_pos h]
    rw [o]; unfold SF
    rw [if_pos h, if_neg (by rw [e1]; omega), e1, show (i / l + 1) / 2 = i / l / 2 by omega, Nat.add_sub_cancel]; ring
  · have o : SI l y (SF l z a) i = y (i / l / 2) * (SF l z a (i - l) - SF l z a i) := by unfold SI; rw [if_neg h]
    have h3 : 0 < i / l := by rcases Nat.eq_zero_or_pos (i / l) with e | e; exacts [absurd (by rw [e]) h, e]
    have hli : l ≤ i := by
      by_contra hc
      rw [Nat.div_eq_of_lt (by omega)] at h3; exact lt_irrefl _ h3
    have e2 : (i - l) / l = i / l - 1 := by have := Nat.add_div_right (i - l) hl; rw [Nat.sub_add_cancel hli] at this; omega
    rw [o]; unfold SF
    rw [if_neg h, if_pos (by rw [e2]; omega), e2, show (i / l - 1) / 2 = i / l / 2 by omega, Nat.sub_add_cancel hli]
    linear_combination 2 * a i * hb
theorem SI_smul (l : ℕ) (y a : ℕ → R) (c : R) : SI l y (fun i => c * a i) = fun i => c * SI l y a i := by
  funext i; unfold SI; split_ifs <;> ring
theorem BW_FW {n : ℕ} {z y : ℕ → R} (hz : ∀ b < n / 2, y b * z b = 1) : ∀ (k : ℕ), 2 ^ k ∣ n → ∀ (a : ℕ → R), ∀ i < n, BW y k (FW z k a) i = 2 ^ k * a i
  | 0, _, a, i, _ => by simp [BW, FW]
  | k + 1, hn, a, i, hi => by
    have hl : 0 < 2 ^ k := by positivity
    have hn' : 2 * 2 ^ k ∣ n := by rwa [pow_succ'] at hn
    rw [BW, FW, SI_congr hl hn' y (BW_FW hz k ((Dvd.intro_left _ rfl).trans hn') _) i hi, SI_smul]
    dsimp only
    rw [SI_SF hl hn' (fun b hb => hz b (hb.trans_le (Nat.div_le_div_right (Nat.div_le_self _ _)))) a i hi]
    ring

theorem sum_two (N : ℕ) (f : ℕ → R) : ∑ t ∈ range (2 * N), f t = ∑ s ∈ range N, (f (2 * s) + f (2 * s + 1)) := by
  induction N with
  | zero => simp
  | succ N ih => rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ]; ring

/-- the values of a polynomial at the roots: `L` steps are done, `k` are left -/
theorem FW_eval {n K : ℕ} (hK : n = 2 ^ K) {z : ℕ → R} (hz : ∀ L, L < K → ∀ b < 2 ^ L, z b ^ 2 = rt z L b) (a : ℕ → R) :
    ∀ (k L : ℕ), L + k = K → ∀ (A : ℕ → R), (∀ j < n, A j = ∑ t ∈ range (2 ^ L), a (j % 2 ^ k + t * 2 ^ k) * rt z L (j / 2 ^ k) ^ t) →
      ∀ j < n, FW z k A j = ∑ t ∈ range n, a t * rt z K j ^ t
  | 0, L, hL, A, hA, j, hj => by
    obtain rfl : L = K := by omega
    simpa [FW, hK, Nat.mod_one] using hA j hj
  | k + 1, L, hL, A, hA, j, hj => by
    rw [FW]
    refine FW_eval hK hz a k (L + 1) (by omega) _ (fun j hj => ?_) j hj
    clear * - hz hA hj hK hL
    have hl : 0 < 2 ^ k := by positivity
    have hn : 2 * 2 ^ k ∣ n := by rw [hK, ← pow_succ']; exact pow_dvd_pow _ (by omega)
    have hb : j / 2 ^ k / 2 < 2 ^ L := by
      have := (idx hl hj hn).2
      rwa [hK, ← hL, show 2 ^ (L + (k + 1)) = 2 ^ L * 2 * 2 ^ k by ring, Nat.mul_div_cancel _ hl, Nat.mul_div_cancel _ two_pos] at this
    have hsq := hz L (by omega) _ hb
    have hd := Nat.div_add_mod j (2 ^ k)
    have hm := Nat.mod_lt j hl
    generalize hq : j / 2 ^ k = q at *
    generalize hr : j % 2 ^ k = r at *
    generalize hc : z (q / 2) = c at *
    have key : ∀ e < 2, ∀ x, x = 2 ^ k * (2 * (q / 2) + e) + r → x < n → A x = ∑ s ∈ range (2 ^ L), a (r + (2 * s + e) * 2 ^ k) * (c ^ 2) ^ s := by
      intro e he x hx hxn
      rw [hA x hxn, hsq]
      have h1 : x = 2 ^ (k + 1) * (q / 2) + (e * 2 ^ k + r) := by rw [hx]; ring
      have h2 : e * 2 ^ k + r < 2 ^ (k + 1) := by rw [pow_succ]; nlinarith
      refine sum_congr rfl fun s _ => ?_
      rw [show x / 2 ^ (k + 1) = q / 2 by rw [h1, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt h2, add_zero], show x % 2 ^ (k + 1) = e * 2 ^ k + r by rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]]
      congr 2; ring
    rw [show 2 ^ (L + 1) = 2 * 2 ^ L by ring, sum_two]
    unfold SF
    rw [hq, hc]
    have hjl := (idx hl hj hn).1
    rw [hq] at hjl
    split_ifs with h
    · rw [key 0 (by omega) j (by rw [← hd, show 2 * (q / 2) + 0 = q by omega]) hj, key 1 (by omega) (j + 2 ^ k) (by rw [← hd]; nth_rewrite 1 [show q = 2 * (q / 2) by omega]; ring) (hjl h), mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun s _ => ?_
      simp only [rt, h, if_true, hc, add_zero]
      ring
    · have hq1 : q = 2 * (q / 2) + 1 := by omega
      have hle : 2 ^ k ≤ j := by rw [← hd, hq1]; nlinarith [Nat.zero_le (2 ^ k * (2 * (q / 2)))]
      rw [key 0 (by omega) (j - 2 ^ k) (by apply Nat.sub_eq_of_eq_add; rw [← hd]; nth_rewrite 1 [hq1]; ring) (by omega), key 1 (by omega) j (by rw [← hd, ← hq1]) hj, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun s _ => ?_
      have e2 : (-c) ^ (2 * s) = (c ^ 2) ^ s := by rw [pow_mul, neg_sq]
      simp only [rt, h, if_false, hc, add_zero, pow_succ (-c) (2 * s), e2]
      ring

theorem rt_pow {K : ℕ} {z : ℕ → R} (hz : ∀ L, L < K → ∀ b < 2 ^ L, z b ^ 2 = rt z L b) : ∀ L ≤ K, ∀ b < 2 ^ L, rt z L b ^ 2 ^ L = 1
  | 0, _, b, _ => by simp [rt]
  | L + 1, hL, b, hb => by
    have h1 : b / 2 < 2 ^ L := by rw [pow_succ] at hb; omega
    have : rt z (L + 1) b ^ 2 = rt z L (b / 2) := by rw [← hz L (by omega) _ h1, rt]; split_ifs <;> ring
    rw [pow_succ', pow_mul, this, rt_pow hz L (by omega) _ h1]

/-- cyclic correlation -/
def corr (n : ℕ) (x y : ℕ → R) (k : ℕ) : R := ∑ i ∈ range n, x i * y ((i + k) % n)

theorem corr_eval {n : ℕ} (hn : 0 < n) {r : R} (hr : r ^ n = 1) (x y : ℕ → R) :
    (∑ t ∈ range n, x ((n - t) % n) * r ^ t) * ∑ t ∈ range n, y t * r ^ t = ∑ k ∈ range n, corr n x y k * r ^ k := by
  have hp : ∀ m, r ^ (m % n) = r ^ m := fun m => by conv_rhs => rw [← Nat.div_add_mod m n, pow_add, pow_mul, hr, one_pow, one_mul]
  have e1 : ∑ t ∈ range n, x ((n - t) % n) * r ^ t = ∑ i ∈ range n, x i * r ^ ((n - i) % n) := by
    refine sum_nbij' (fun t => (n - t) % n) (fun t => (n - t) % n) (fun t _ => mem_range.2 (Nat.mod_lt _ hn)) (fun t _ => mem_range.2 (Nat.mod_lt _ hn)) ?_ ?_ ?_
    all_goals
      intro t ht
      have ht := mem_range.1 ht
      have : (n - (n - t) % n) % n = t := by
        rcases Nat.eq_zero_or_pos t with rfl | h0
        · simp
        · rw [Nat.mod_eq_of_lt (show n - t < n by omega), show n - (n - t) = t by omega, Nat.mod_eq_of_lt ht]
    · exact this
    · exact this
    · rw [this]
  rw [e1, sum_mul]
  simp only [corr, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  rw [mul_sum]
  -- `t = (i + k) mod n`
  symm
  refine sum_nbij' (fun k => (i + k) % n) (fun t => (t + (n - i)) % n) (fun t _ => mem_range.2 (Nat.mod_lt _ hn)) (fun t _ => mem_range.2 (Nat.mod_lt _ hn)) ?_ ?_ ?_
  · intro k hk
    have hk := mem_range.1 hk
    rw [Nat.mod_add_mod, show i + k + (n - i) = k + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  · intro t ht
    have ht := mem_range.1 ht
    rw [Nat.add_mod_mod, show i + (t + (n - i)) = t + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
  · intro k hk
    rw [hp, hp]
    have : r ^ (n - i) * r ^ (i + k) = r ^ k := by rw [← pow_add, show n - i + (i + k) = n + k by omega, pow_add, hr, one_mul]
    linear_combination (-(x i * y ((i + k) % n))) * this
end ring

/-! ### Arrays of residues -/
/-- `red` is reduction modulo `p`, `P = p` -/
structure Red (red : UInt64 → UInt32) (P : UInt64) (p : ℕ) : Prop where
  red : ∀ x, (red x).toNat = x.toNat % p
  P : P.toNat = p
  pos : 0 < p
  lt : p < 2 ^ 32
theorem redA_ok : Red redA 3221225473 pA := by
  refine ⟨fun x => ?_, rfl, by decide, by decide⟩
  have : x.toNat % 3221225473 < 3221225473 := Nat.mod_lt _ (by norm_num)
  simp only [redA, UInt64.toNat_toUInt32, UInt64.toNat_mod, pA]
  exact Nat.mod_eq_of_lt (show x.toNat % 3221225473 < 2 ^ 32 by omega)
theorem redB_ok : Red redB 3489660929 pB := by
  refine ⟨fun x => ?_, rfl, by decide, by decide⟩
  have : x.toNat % 3489660929 < 3489660929 := Nat.mod_lt _ (by norm_num)
  simp only [redB, UInt64.toNat_toUInt32, UInt64.toNat_mod, pB]
  exact Nat.mod_eq_of_lt (show x.toNat % 3489660929 < 2 ^ 32 by omega)

/-- entry `i` as a residue -/
def vz (p : ℕ) (a : Array UInt32) (i : ℕ) : ZMod p := ((a.getD i 0).toNat : ZMod p)
/-- all entries are reduced -/
def Rd (p : ℕ) (a : Array UInt32) : Prop := ∀ i, (a.getD i 0).toNat < p
theorem at_nat (a : Array UInt32) (i : ℕ) : (at' a i).toNat = (a.getD i 0).toNat := UInt32.toNat_toUInt64 _
theorem u32 (x : UInt32) : x.toNat < 2 ^ 32 := UInt32.toNat_lt x

variable {red : UInt64 → UInt32} {P : UInt64} {p : ℕ}
theorem Red.val (h : Red red P p) (x : UInt64) : ((red x).toNat : ZMod p) = (x.toNat : ZMod p) := by rw [h.red, ZMod.natCast_mod]
/-- `s + x y` does not overflow -/
theorem mac_nat {s x y : UInt64} (hs : s.toNat < 2 ^ 32) (hx : x.toNat < 2 ^ 32) (hy : y.toNat < 2 ^ 32) : (s + x * y).toNat = s.toNat + x.toNat * y.toNat := by
  have h1 : x.toNat * y.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
  rw [UInt64.toNat_add, UInt64.toNat_mul, Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)]
theorem mul_nat {x y : UInt64} (hx : x.toNat < 2 ^ 32) (hy : y.toNat < 2 ^ 32) : (x * y).toNat = x.toNat * y.toNat := by
  have h1 : x.toNat * y.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
  rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega)]
theorem at_lt (a : Array UInt32) (i : ℕ) : (at' a i).toNat < 2 ^ 32 := by rw [at_nat]; exact u32 _
theorem Red.mac (h : Red red P p) (s x y : UInt64) (hs : s.toNat < 2 ^ 32) (hx : x.toNat < 2 ^ 32) (hy : y.toNat < 2 ^ 32) :
    ((red (s + x * y)).toNat : ZMod p) = s.toNat + x.toNat * y.toNat := by rw [h.val, mac_nat hs hx hy]; push_cast; rfl
theorem Red.sub_nat (h : Red red P p) {x : UInt64} (hx : x.toNat < p) : (P - x).toNat = p - x.toNat := by
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [h.P]; exact hx.le)), h.P]
theorem Red.add (h : Red red P p) (x y : UInt64) (hx : x.toNat < 2 ^ 32) (hy : y.toNat < 2 ^ 32) : ((red (x + y)).toNat : ZMod p) = x.toNat + y.toNat := by
  rw [h.val, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]; push_cast; rfl
theorem cast_sub' {x : ℕ} (hx : x < p) : ((p - x : ℕ) : ZMod p) = -(x : ZMod p) := by rw [Nat.cast_sub hx.le]; simp

theorem stepF_ok (h : Red red P p) {n l : ℕ} (z : Array UInt32) {a : Array UInt32} (ha : Rd p a) :
    Rd p (stepF red P n l z a) ∧ ∀ i < n, vz p (stepF red P n l z a) i = SF l (vz p z) (vz p a) i := by
  have hr : ∀ x, (red x).toNat < p := fun x => by rw [h.red]; exact Nat.mod_lt _ h.pos
  constructor
  · intro i
    unfold stepF; rw [tab_getD]
    split_ifs <;> first | exact hr _ | exact h.pos
  · intro i hi
    have a1 : (at' a i).toNat < p := by rw [at_nat]; exact ha i
    have l32 := h.lt
    unfold vz stepF SF; rw [tab_lt _ _ hi]
    split_ifs
    · rw [h.mac _ _ _ (at_lt _ _) (at_lt _ _) (at_lt _ _)]; simp only [at_nat]
    · have s1 := h.sub_nat a1
      rw [h.add _ _ (at_lt _ _) (by rw [UInt32.toNat_toUInt64]; exact u32 _), UInt32.toNat_toUInt64, h.val, mul_nat (at_lt _ _) (by rw [s1]; omega), s1]
      push_cast
      rw [cast_sub' a1]; simp only [at_nat]; ring
theorem stepI_ok (h : Red red P p) {n l : ℕ} (y : Array UInt32) {a : Array UInt32} (ha : Rd p a) :
    Rd p (stepI red P n l y a) ∧ ∀ i < n, vz p (stepI red P n l y a) i = SI l (vz p y) (vz p a) i := by
  have hr : ∀ x, (red x).toNat < p := fun x => by rw [h.red]; exact Nat.mod_lt _ h.pos
  constructor
  · intro i
    unfold stepI; rw [tab_getD]
    split_ifs <;> first | exact hr _ | exact h.pos
  · intro i hi
    have a1 : (at' a i).toNat < p := by rw [at_nat]; exact ha i
    have l32 := h.lt
    unfold vz stepI SI; rw [tab_lt _ _ hi]
    split_ifs
    · rw [h.add _ _ (at_lt _ _) (at_lt _ _)]; simp only [at_nat]
    · have s1 := h.sub_nat a1
      rw [h.val, mul_nat (at_lt _ _) (by rw [UInt32.toNat_toUInt64]; exact u32 _), UInt32.toNat_toUInt64]
      push_cast
      rw [h.add _ _ (at_lt _ _) (by rw [s1]; omega), s1, cast_sub' a1]; simp only [at_nat]; ring
theorem FW_congr {R : Type*} [CommRing R] {n : ℕ} (z : ℕ → R) : ∀ (k : ℕ), 2 ^ k ∣ n → ∀ {a b : ℕ → R}, (∀ i < n, a i = b i) → ∀ i < n, FW z k a i = FW z k b i
  | 0, _, _, _, h => h
  | k + 1, hn, _, _, h => FW_congr z k ((Dvd.intro_left _ (pow_succ' 2 k).symm).trans hn) (SF_congr (by positivity) (by rwa [pow_succ'] at hn) z h)
theorem fwd_ok (h : Red red P p) {n : ℕ} (z : Array UInt32) : ∀ (k : ℕ), 2 ^ k ∣ n → ∀ {a : Array UInt32}, Rd p a → Rd p (fwd red P n z k a) ∧ ∀ i < n, vz p (fwd red P n z k a) i = FW (vz p z) k (vz p a) i
  | 0, _, _, ha => ⟨ha, fun _ _ => rfl⟩
  | k + 1, hn, a, ha => by
    have hn' := (Dvd.intro_left _ (pow_succ' 2 k).symm).trans hn
    obtain ⟨h1, h2⟩ := stepF_ok h (n := n) (l := 2 ^ k) z ha
    obtain ⟨h3, h4⟩ := fwd_ok h z k hn' h1
    exact ⟨h3, fun i hi => (h4 i hi).trans (FW_congr _ k hn' h2 i hi)⟩
theorem bwd_ok (h : Red red P p) {n : ℕ} (y : Array UInt32) : ∀ (k : ℕ), 2 ^ k ∣ n → ∀ {a : Array UInt32}, Rd p a → Rd p (bwd red P n y k a) ∧ ∀ i < n, vz p (bwd red P n y k a) i = BW (vz p y) k (vz p a) i
  | 0, _, _, ha => ⟨ha, fun _ _ => rfl⟩
  | k + 1, hn, a, ha => by
    have hn' := (Dvd.intro_left _ (pow_succ' 2 k).symm).trans hn
    obtain ⟨h3, h4⟩ := bwd_ok h y k hn' ha
    obtain ⟨h1, h2⟩ := stepI_ok h (n := n) (l := 2 ^ k) y h3
    exact ⟨h1, fun i hi => (h2 i hi).trans (SI_congr (by positivity) (by rwa [pow_succ'] at hn) _ h4 i hi)⟩

theorem twOK_ok {K : ℕ} {z y : Array UInt32} (h : twOK p (2 ^ K / 2) z y = true) :
    (∀ b < 2 ^ K / 2, vz p y b * vz p z b = 1) ∧ ∀ L, L < K → ∀ b < 2 ^ L, vz p z b ^ 2 = rt (vz p z) L b := by
  simp only [twOK, Bool.and_eq_true, Nat.beq_eq, allLt_iff] at h
  obtain ⟨h0, h⟩ := h
  have cast : ∀ {x y : ℕ}, x % p = y % p → (x : ZMod p) = y := fun h => (ZMod.natCast_eq_natCast_iff' _ _ _).2 h
  have one : ∀ {x : ℕ}, x % p = 1 → (x : ZMod p) = 1 := fun {x} h => by rw [← ZMod.natCast_mod, h, Nat.cast_one]
  have z0 : vz p z 0 = 1 := one h0
  refine ⟨fun b hb => ?_, fun L hL b hb => ?_⟩
  · have := one (h b hb).1
    push_cast at this; rw [mul_comm]; exact this
  · have hb' : b < 2 ^ K / 2 := by
      have : 2 ^ (L + 1) ≤ 2 ^ K := Nat.pow_le_pow_right two_pos hL
      rw [pow_succ] at this; omega
    rcases Nat.eq_zero_or_pos b with rfl | h1
    · cases L <;> simp [rt, z0]
    · obtain ⟨L, rfl⟩ : ∃ M, L = M + 1 := ⟨L - 1, by rcases L with _ | L; simp at hb; omega; omega⟩
      have := (h b hb').2
      simp only [Bool.or_eq_true, Nat.beq_eq] at this
      replace this := this.resolve_left (by omega)
      show _ = if b % 2 = 0 then vz p z (b / 2) else -vz p z (b / 2)
      split_ifs with e
      · rw [if_pos e, Nat.beq_eq] at this
        have := cast this; push_cast at this; rw [pow_two]; exact this
      · rw [if_neg e, Nat.beq_eq] at this
        have h2 : (((z.getD b 0).toNat * (z.getD b 0).toNat + (z.getD (b / 2) 0).toNat : ℕ) : ZMod p) = 0 := by
          rw [← ZMod.natCast_mod, this, Nat.cast_zero]
        push_cast at h2; unfold vz; linear_combination h2

/-- **Products of transforms, summed, and back**: `S` holds modulo `p` the values of the polynomial with coefficients `D`. -/
theorem back_ok (h : Red red P p) {K : ℕ} {z y : Array UInt32} (ht : twOK p (2 ^ K / 2) z y = true) {S : Array UInt32} (hS : Rd p S) {D : ℕ → ZMod p}
    (hD : ∀ j < 2 ^ K, vz p S j = ∑ t ∈ range (2 ^ K), D t * rt (vz p z) K j ^ t) :
    Rd p (bwd red P (2 ^ K) y K S) ∧ ∀ i < 2 ^ K, vz p (bwd red P (2 ^ K) y K S) i = 2 ^ K * D i := by
  obtain ⟨t1, t2⟩ := twOK_ok ht
  obtain ⟨h1, h2⟩ := bwd_ok h (n := 2 ^ K) y K dvd_rfl hS
  refine ⟨h1, fun i hi => ?_⟩
  rw [h2 i hi, BW_congr (n := 2 ^ K) _ K dvd_rfl (b := FW (vz p z) K D) (fun j hj => ?_) i hi, BW_FW t1 K dvd_rfl _ i hi]
  rw [hD j hj]
  exact (FW_eval rfl t2 D K 0 (by simp) D (fun j hj => by simp [rt, Nat.mod_eq_of_lt hj]) j hj).symm
/-- the transform holds the values at the roots -/
theorem fwd_eval (h : Red red P p) {K : ℕ} {z y : Array UInt32} (ht : twOK p (2 ^ K / 2) z y = true) {a : Array UInt32} (ha : Rd p a) :
    Rd p (fwd red P (2 ^ K) z K a) ∧ ∀ j < 2 ^ K, vz p (fwd red P (2 ^ K) z K a) j = ∑ t ∈ range (2 ^ K), vz p a t * rt (vz p z) K j ^ t := by
  obtain ⟨h1, h2⟩ := fwd_ok h (n := 2 ^ K) z K dvd_rfl ha
  exact ⟨h1, fun j hj => (h2 j hj).trans (FW_eval rfl (twOK_ok ht).2 _ K 0 (by simp) _ (fun j hj => by simp [rt, Nat.mod_eq_of_lt hj]) j hj)⟩

theorem resid_ok (hp : 0 < p) (h32 : p < 2 ^ 32) (x : ℤ) : (resid p x).toNat < p ∧ ((resid p x).toNat : ZMod p) = x := by
  have h1 : 0 ≤ x % p := Int.emod_nonneg _ (by omega)
  have h2 : x % p < p := Int.emod_lt_of_pos _ (by omega)
  have h3 : (resid p x).toNat = (x % p).toNat := by
    show (x % p).toNat % 2 ^ 32 = _
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨by rw [h3]; omega, ?_⟩
  rw [h3]
  have : (((x % p).toNat : ℤ) : ZMod p) = ((x % p : ℤ) : ZMod p) := by rw [Int.toNat_of_nonneg h1]
  rw [← Int.cast_natCast, this]; simp

theorem cvA_ok : cvA.toNat < 2 ^ 32 ∧ pB * cvA.toNat % pA = 1 := by decide +kernel
/-- **Chinese remainders** with sign -/
theorem crt_ok {u v : UInt32} (hv : v.toNat < pB) {x : ℤ} (h1 : (u.toNat : ZMod pA) = x) (h2 : (v.toNat : ZMod pB) = x) (hx : 2 * |x| < pA * pB) : crt cvA u v = x := by
  obtain ⟨c1, c2⟩ := cvA_ok
  have hA := redA_ok
  have v32 := u32 v; have u32' := u32 u
  have e0 : (6442450946 - v.toUInt64).toNat = 6442450946 - v.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [UInt32.toNat_toUInt64]; show v.toNat ≤ 6442450946; omega)), UInt32.toNat_toUInt64]; rfl
  have e1 : (redA (u.toUInt64 + (6442450946 - v.toUInt64))).toNat = (u.toNat + (6442450946 - v.toNat)) % pA := by
    rw [hA.red, UInt64.toNat_add, e0, UInt32.toNat_toUInt64, Nat.mod_eq_of_lt (a := _ + _) (by omega)]
  have e2 : (redA ((redA (u.toUInt64 + (6442450946 - v.toUInt64))).toUInt64 * cvA)).toNat = (u.toNat + (6442450946 - v.toNat)) % pA * cvA.toNat % pA := by
    rw [hA.red, mul_nat (by rw [UInt32.toNat_toUInt64]; exact u32 _) c1, UInt32.toNat_toUInt64, e1]
  set w := (u.toNat + (6442450946 - v.toNat)) % pA * cvA.toNat % pA with hw
  have hwA : w < pA := Nat.mod_lt _ (by decide)
  have e3 : (v.toUInt64 + 3489660929 * (redA ((redA (u.toUInt64 + (6442450946 - v.toUInt64))).toUInt64 * cvA)).toUInt64).toNat = v.toNat + pB * w := by
    rw [mac_nat (by rw [UInt32.toNat_toUInt64]; exact v32) (by decide) (by rw [UInt32.toNat_toUInt64]; exact u32 _), UInt32.toNat_toUInt64, UInt32.toNat_toUInt64, e2]; rfl
  have hr : v.toNat + pB * w < pA * pB := by simp only [pA, pB] at *; omega
  -- the residues
  have rB : ((v.toNat + pB * w : ℕ) : ZMod pB) = x := by push_cast; rw [h2]; simp
  have rA : ((v.toNat + pB * w : ℕ) : ZMod pA) = x := by
    have c3 : (pB : ZMod pA) * cvA.toNat = 1 := by
      have := (ZMod.natCast_eq_natCast_iff' (pB * cvA.toNat) 1 pA).2 (by rw [c2]; decide)
      push_cast at this; exact this
    have hle : v.toNat ≤ 6442450946 := by omega
    have c4 : ((6442450946 : ℕ) : ZMod pA) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (by decide)
    push_cast [hw, ZMod.natCast_mod, Nat.cast_sub hle]
    rw [h1]
    have c5 : (6442450946 : ZMod pA) = 0 := by exact_mod_cast c4
    linear_combination ((x : ZMod pA) - v.toNat) * c3 + (pB : ZMod pA) * cvA.toNat * c5
  have dv : ((pA * pB : ℕ) : ℤ) ∣ ((v.toNat + pB * w : ℕ) : ℤ) - x := by
    have a1 : (pA : ℤ) ∣ ((v.toNat + pB * w : ℕ) : ℤ) - x := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by push_cast at rA ⊢; rw [rA, sub_self])
    have a2 : (pB : ℤ) ∣ ((v.toNat + pB * w : ℕ) : ℤ) - x := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by push_cast at rB ⊢; rw [rB, sub_self])
    push_cast
    exact IsCoprime.mul_dvd (Nat.isCoprime_iff_coprime.2 (by decide)) a1 a2
  unfold crt
  dsimp only
  generalize hR : v.toUInt64 + 3489660929 * (redA ((redA (u.toUInt64 + (6442450946 - v.toUInt64))).toUInt64 * cvA)).toUInt64 = r at e3 ⊢
  have hlt : r < 5620492338313822209 ↔ r.toNat < 5620492338313822209 := UInt64.lt_iff_toNat_lt
  rw [← e3] at dv hr
  obtain ⟨q, hq⟩ := dv
  have hpq : ((pA * pB : ℕ) : ℤ) = 11240984676627644417 := by decide
  have hpq' : pA * pB = 11240984676627644417 := by decide
  rw [hpq] at hq
  have hx' : 2 * |x| < 11240984676627644417 := by have := hpq; push_cast at this; rw [← this]; exact_mod_cast hx
  have a := abs_lt.1 (show |x| < 5620492338313822209 by omega)
  split_ifs with hc
  · rw [hlt] at hc; omega
  · rw [hlt] at hc; omega
end SigmaFifteen.Pr
