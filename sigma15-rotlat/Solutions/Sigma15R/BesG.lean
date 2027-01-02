import Solutions.Sigma15R.BesF
import Mathlib.Algebra.BigOperators.Intervals
/-! # Scans of Bessel series: packed numbers, the sums over shells and modes -/
set_option autoImplicit false
set_option maxRecDepth 100000
noncomputable section
namespace SigmaFifteen.Bes
open SigmaFourteen.Rotlat SigmaFifteen.FarR Finset

/-! ### Packed numbers -/
def PZ (w n : ℕ) (f : ℕ → ℤ) : ℤ := ∑ i ∈ range n, f i * 2 ^ (w * i)
def PN (w n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ i ∈ range n, f i * 2 ^ (w * i)

theorem range_map_succ {α : Type*} (n : ℕ) (f : ℕ → α) : (List.range (n + 1)).map f = f 0 :: (List.range n).map fun i => f (i + 1) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
theorem pack_eq (w : ℕ) : ∀ (n : ℕ) (f : ℕ → ℤ), pack w ((List.range n).map f) = PZ w n f
  | 0, f => by simp [pack, PZ]
  | n + 1, f => by
    have ih := pack_eq w n fun i => f (i + 1)
    rw [range_map_succ]
    have : pack w (f 0 :: (List.range n).map fun i => f (i + 1)) = f 0 + (pack w ((List.range n).map fun i => f (i + 1))) <<< w := rfl
    rw [this, ih, Int.shiftLeft_eq]; unfold PZ
    rw [sum_range_succ', sum_mul, add_comm]
    simp only [mul_zero, pow_zero, mul_one]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.mul_succ, pow_add]; push_cast; ring
theorem PN_succ (w n : ℕ) (f : ℕ → ℕ) : PN w (n + 1) f = f 0 + 2 ^ w * PN w n (fun i => f (i + 1)) := by
  unfold PN
  rw [sum_range_succ', mul_sum, add_comm]
  simp only [mul_zero, pow_zero, mul_one]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.mul_succ, pow_add]; ring
theorem PN_add (w a b : ℕ) (f : ℕ → ℕ) : PN w (a + b) f = PN w a f + 2 ^ (w * a) * PN w b (fun i => f (a + i)) := by
  unfold PN
  rw [sum_range_add, mul_sum]; congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.mul_add, pow_add]; ring
theorem PN_lt (w : ℕ) : ∀ (n : ℕ) (f : ℕ → ℕ), (∀ i < n, f i < 2 ^ w) → PN w n f < 2 ^ (w * n)
  | 0, f, _ => by simp [PN]
  | n + 1, f, h => by
    rw [PN_succ, Nat.mul_succ, pow_add, mul_comm (2 ^ (w * n))]
    have h1 := PN_lt w n (fun i => f (i + 1)) fun i hi => h (i + 1) (by omega)
    have h0 := h 0 (by omega)
    calc _ < 2 ^ w + 2 ^ w * PN w n (fun i => f (i + 1)) := by omega
      _ = 2 ^ w * (PN w n (fun i => f (i + 1)) + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h1
theorem digN_eq (w : ℕ) (h : ℤ) : ∀ (n : ℕ) (f : ℕ → ℕ), (∀ i < n, f i < 2 ^ w) → digN w h n (PN w n f) = (List.range n).map fun i => (f i : ℤ) - h
  | 0, f, _ => rfl
  | n + 1, f, H => by
    have ih := digN_eq w h n (fun i => f (i + 1)) fun i hi => H (i + 1) (by omega)
    have h0 := H 0 (by omega)
    rw [range_map_succ, ← ih, PN_succ]
    have e1 : (f 0 + 2 ^ w * PN w n fun i => f (i + 1)) % 2 ^ w = f 0 := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    have e2 : (f 0 + 2 ^ w * PN w n fun i => f (i + 1)) >>> w = PN w n fun i => f (i + 1) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h0, zero_add]
    rw [digN, e1, e2]; rfl
theorem digT_eq (w : ℕ) (h : ℤ) : ∀ (k n : ℕ) (f : ℕ → ℕ), (∀ i < n, f i < 2 ^ w) → digT w h k n (PN w n f) = (List.range n).map fun i => (f i : ℤ) - h
  | 0, n, f, H => digN_eq w h n f H
  | k + 1, n, f, H => by
    rw [digT]
    split_ifs with hn
    · exact digN_eq w h n f H
    · dsimp only
      set a := n / 2 with ha
      have hab : n = a + (n - a) := by omega
      have l := PN_lt w a f fun i hi => H i (by omega)
      have e0 : PN w n f = PN w a f + 2 ^ (w * a) * PN w (n - a) (fun i => f (a + i)) := by
        conv_lhs => rw [hab]
        exact PN_add w a (n - a) f
      have e1 : PN w n f >>> (w * a) = PN w (n - a) fun i => f (a + i) := by
        rw [e0, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt l, zero_add]
      have e2 : PN w n f - (PN w (n - a) fun i => f (a + i)) <<< (w * a) = PN w a f := by
        rw [e0, Nat.shiftLeft_eq, mul_comm (2 ^ (w * a)), Nat.add_sub_cancel]
      rw [e1, e2, digT_eq w h k a f fun i hi => H i (by omega), digT_eq w h k (n - a) _ fun i hi => H (a + i) (by omega)]
      conv_rhs => rw [hab, List.range_add, List.map_append, List.map_map]
      rfl
theorem ones_eq (w n : ℕ) : ones w n = PZ w n fun _ => 2 ^ (w - 1) := by
  unfold ones; rw [← pack_eq]; congr 1
  exact (List.map_const' ..).symm ▸ by simp
/-- **the digits come back** -/
theorem dig_eq {w n : ℕ} (hw : 0 < w) {f : ℕ → ℤ} (hf : ∀ i < n, |f i| < 2 ^ (w - 1)) : dig w n (ones w n) (PZ w n f) = (List.range n).map f := by
  have p2 : (2 : ℤ) ^ w = 2 ^ (w - 1) + 2 ^ (w - 1) := by obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'; simp [pow_succ]; ring
  have nn : ∀ i < n, ((f i + 2 ^ (w - 1)).toNat : ℤ) = f i + 2 ^ (w - 1) := fun i hi => Int.toNat_of_nonneg (by have := (abs_lt.1 (hf i hi)).1; linarith)
  have e : (PZ w n f + ones w n).toNat = PN w n fun i => (f i + 2 ^ (w - 1)).toNat := by
    have : PZ w n f + ones w n = ((PN w n fun i => (f i + 2 ^ (w - 1)).toNat : ℕ) : ℤ) := by
      rw [ones_eq]; unfold PZ PN; rw [← sum_add_distrib]; push_cast
      refine sum_congr rfl fun i hi => ?_
      have := nn i (mem_range.1 hi); push_cast at this; rw [this]; ring
    rw [this]; exact Int.toNat_natCast _
  unfold dig; rw [e, digT_eq w _ 10 n _ fun i hi => ?_]
  · refine List.map_congr_left fun i hi => ?_
    rw [nn i (List.mem_range.1 hi)]; ring
  · have := nn i hi; have h2 := (abs_lt.1 (hf i hi)).2
    have : ((f i + 2 ^ (w - 1)).toNat : ℤ) < 2 ^ w := by rw [this, p2]; linarith
    exact_mod_cast this

/-! ### Sums over the shells -/
/-- the program's value of `J_m` at a shell, unit `2^-33` -/
def Vs (e j : ℕ) (w q : ℤ) (s : Sh) (m : ℕ) : ℤ := let p := j01 tab s e j w q; vv (p.2.2 >>> 5) p.1 p.2.1 m

theorem row_fun (dl v0 v1 : ℤ) (M n : ℕ) (A B : ℕ → ℕ → ℤ) :
    row dl dl v0 v1 ((List.range M).map fun m => PZ 72 n (A m)) ((List.range M).map fun m => PZ 72 n (B m)) = (List.range M).map fun m => PZ 72 n fun z => A m z + B m z * vv dl v0 v1 m := by
  have h := row_get dl v0 v1 ((List.range M).map fun m => PZ 72 n (A m)) ((List.range M).map fun m => PZ 72 n (B m)) 0 (by simp)
  have e1 : (((0 : ℕ) : ℤ) + 1) * dl = dl := by push_cast; ring
  rw [e1] at h
  have e2 : vv dl v0 v1 0 = v0 := rfl
  have e3 : vv dl v0 v1 (0 + 1) = v1 := rfl
  rw [e2, e3] at h
  rw [h]; simp only [List.length_map, List.length_range]
  refine List.map_congr_left fun m hm => ?_
  have hm := List.mem_range.1 hm
  have g : ∀ f : ℕ → ℤ, ((List.range M).map f).getD m 0 = f m := fun f => by simp [List.getD_eq_getElem?_getD, hm]
  rw [g, g, zero_add]; unfold PZ; rw [sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem accs_eq (e j : ℕ) (w q : ℤ) (M n : ℕ) : ∀ (l : List Sh) (co : ℕ → ℕ → ℕ → ℤ) (A : ℕ → ℕ → ℤ),
    accs tab e j w q l ((List.range l.length).map fun s => (List.range M).map fun m => PZ 72 n (co s m)) ((List.range M).map fun m => PZ 72 n (A m)) =
      (List.range M).map fun m => PZ 72 n fun z => A m z + ∑ s ∈ range l.length, co s m z * Vs e j w q (l.getD s default) m
  | [], co, A => by simp [accs]
  | s :: l, co, A => by
    rw [List.length_cons, range_map_succ]
    have e0 : ∀ cs a, accs tab e j w q (s :: l) (((List.range M).map fun m => PZ 72 n (co 0 m)) :: cs) a =
      accs tab e j w q l cs (row ((j01 tab s e j w q).2.2 >>> 5) ((j01 tab s e j w q).2.2 >>> 5) (j01 tab s e j w q).1 (j01 tab s e j w q).2.1 a ((List.range M).map fun m => PZ 72 n (co 0 m))) := fun _ _ => rfl
    rw [e0, row_fun, accs_eq e j w q M n l (fun s => co (s + 1))]
    refine List.map_congr_left fun m _ => ?_
    congr 1; funext z
    rw [sum_range_succ']; simp only [List.getD_cons_zero, List.getD_cons_succ]
    unfold Vs; dsimp only; ring

/-! ### Sums over the modes -/
theorem zip_range {α β γ : Type*} (f : α → β → γ) (g : ℕ → α) (h : ℕ → β) (n : ℕ) : List.zipWith f ((List.range n).map g) ((List.range n).map h) = (List.range n).map fun i => f (g i) (h i) := by
  rw [List.zipWith_map, List.zipWith_self]
theorem modes_eq (n : ℕ) : ∀ (M m0 : ℕ) (C : ℕ → ℤ) (F : ℕ → ℕ → ℤ) (S : ℕ → ℤ × ℕ), (∀ m < M, ∀ z < n, |F m z| < 2 ^ 71) →
    modes n (ones 72 n) m0 ((List.range M).map C) ((List.range M).map fun m => PZ 72 n (F m)) ((List.range n).map S) =
      (List.range n).map fun z => ((S z).1 + ∑ m ∈ range M, F m z >>> 27 * C m, (S z).2 + ∑ m ∈ range M, ((m0 + m) * (m0 + m) + 1) * (F m z >>> 27).natAbs)
  | 0, m0, C, F, S, _ => by simp [modes]
  | M + 1, m0, C, F, S, h => by
    rw [range_map_succ, range_map_succ, modes, dig_eq (by norm_num) (h 0 (by omega)), zip_range,
      modes_eq n M (m0 + 1) (fun m => C (m + 1)) (fun m => F (m + 1)) _ fun m hm => h (m + 1) (by omega)]
    refine List.map_congr_left fun z _ => ?_
    rw [sum_range_succ', sum_range_succ']
    unfold up1; dsimp only
    refine Prod.ext ?_ ?_
    · simp only; ring
    · simp only [add_zero]
      have : ∀ m, (m0 + 1 + m) = (m0 + (m + 1)) := fun m => by ring
      simp only [this]; ring

theorem vals_eq (na : ℕ) : ∀ (n : ℕ) (S : ℕ → ℤ × ℕ) (G : ℕ → ℕ → ℤ) (c : ℕ → ℤ) (e : ℕ → ℕ), (∀ z < n, (S z).1 = PZ 96 na (G z)) → (∀ z < n, ∀ a < na, |G z a| < 2 ^ 95) →
    vals na (ones 96 na) ((List.range n).map S) ((List.range n).map c) ((List.range n).map e) =
      (List.range n).map fun z => (List.range na).map fun a => G z a >>> 30 + (c z * 64 + ((e z + (S z).2 * 5054 / 2 ^ 30 + 2 : ℕ) : ℤ))
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, S, G, c, e, h1, h2 => by
    have ih := vals_eq na n (fun z => S (z + 1)) (fun z => G (z + 1)) (fun z => c (z + 1)) (fun z => e (z + 1)) (fun z hz => h1 (z + 1) (by omega)) fun z hz => h2 (z + 1) (by omega)
    rw [range_map_succ, range_map_succ, range_map_succ, range_map_succ, ← ih, vals, h1 0 (by omega), dig_eq (by norm_num) (h2 0 (by omega)), List.map_map]
    rfl
end SigmaFifteen.Bes
