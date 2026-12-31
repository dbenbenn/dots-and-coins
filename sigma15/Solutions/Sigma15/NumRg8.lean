import Solutions.Sigma15.NumRg5
import Solutions.Sigma15.NumRg7
/-!
# The integer checker: the two loops of a region
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num.Rg
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs
attribute [local irreducible] TU STEP ucrude uend endP dstep pstep PM
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {E : Ω → PQ} {S : Set (PQ × ℝ × ℝ)} {φ : Ω → ℝ × ℝ} {Y : Set PQ}
variable {tab : ℕ} {b : Box} {C : Cell} {F : Fmt}

/-! ### Lanes and bits of growing numbers -/
theorem lane_old {w k j R g : ℕ} (hj : j < k) : rf (R + g * 2 ^ (w * k)) (w * j) w = rf R (w * j) w := by
  obtain ⟨m, rfl⟩ : ∃ m, k = j + 1 + m := ⟨k - (j + 1), by omega⟩
  have e : g * 2 ^ (w * (j + 1 + m)) = 2 ^ (w * j) * (2 ^ w * (g * 2 ^ (w * m))) := by rw [mul_add, mul_add, pow_add, pow_add, mul_one]; ring
  rw [rf_eq, rf_eq, e, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
theorem lane_new {w k R g : ℕ} (hR : R < 2 ^ (w * k)) (hg : g < 2 ^ w) : rf (R + g * 2 ^ (w * k)) (w * k) w = g := by
  rw [rf_eq, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hR, zero_add, Nat.mod_eq_of_lt hg]
theorem lane_lt {w k R g : ℕ} (hR : R < 2 ^ (w * k)) (hg : g < 2 ^ w) : R + g * 2 ^ (w * k) < 2 ^ (w * (k + 1)) := by
  rw [mul_add, mul_one, pow_add]
  have : (g + 1) * 2 ^ (w * k) ≤ 2 ^ w * 2 ^ (w * k) := Nat.mul_le_mul_right _ hg
  rw [mul_comm (2 ^ (w * k))]; rw [add_mul, one_mul] at this; omega
theorem lane_zero {w k j R : ℕ} (hR : R < 2 ^ (w * k)) (hj : k ≤ j) : rf R (w * j) w = 0 := by
  rw [rf_eq, Nat.div_eq_of_lt (hR.trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left w hj))), Nat.zero_mod]
theorem bit_new {X m : ℕ} (hX : X < 2 ^ m) (i : ℕ) : (X + 2 ^ m).testBit i = true ↔ X.testBit i = true ∨ i = m := by
  have e : X + 2 ^ m = 2 ^ m * 1 ||| X := by rw [← Nat.two_pow_add_eq_or_of_lt hX]; ring
  rw [e, mul_one, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_iff, or_comm, @eq_comm _ m]

/-! ### First pass -/
def dS (tab : ℕ) (b : Box) (C : Cell) (F : Fmt) (H : ℕ) : ℕ → DS
  | 0 => ⟨true, 0, 0, 0, Acc.zero, 0, 0⟩
  | k + 1 => dstep tab b C F k (rf H (320 * k) 320) (dS tab b C F H k)
theorem disks_eq (H : ℕ) : ∀ fuel k, disks tab b C F H fuel k (dS tab b C F H k) = dS tab b C F H (k + fuel)
  | 0, _ => rfl
  | fuel + 1, k => (disks_eq H fuel (k + 1)).trans (by rw [show k + 1 + fuel = k + (fuel + 1) by ring])

/-- range record `j` -/
def gk (R j : ℕ) : ℕ := rf R (224 * j) 224
/-- state after `k` records -/
structure Inv1 (F : Fmt) (C : Cell) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (E : Ω → PQ) (Y : Set PQ) (k : ℕ) (s : DS) : Prop where
  X : s.X < 2 ^ (s.prev + 1)
  bit : ∀ i, s.X.testBit i = true ↔ ∃ j < k, gi (gk s.RG j) = i
  RG : s.RG < 2 ^ (224 * k)
  one : ∀ j < k, 1 ≤ gi (gk s.RG j) ∧ gi (gk s.RG j) ≤ s.prev
  mono : ∀ i j, i < j → j < k → gi (gk s.RG i) < gi (gk s.RG j)
  nE : s.nE = ∑ j ∈ range k, if gfE (gk s.RG j) = 0 then 0 else 1
  nS : s.nS = ∑ j ∈ range k, if gfS (gk s.RG j) = 0 then 0 else 1
  geo : (∀ j < k, annIn C (gi (gk s.RG j)) = true) → (∀ j < k, GR F C Y (gk s.RG j)) ∧ Good F (k * (2 * (F.n + 2))) s.A fun p i => ∑ j ∈ range k, DD F C μ E (gk s.RG j) p i

omit [IsProbabilityMeasure μ] in
theorem inv1_step {k g : ℕ} {s s' : DS} (I : Inv1 F C μ E Y k s) (T : StepOK F C μ E Y k g s s') : Inv1 F C μ E Y (k + 1) s' := by
  have old : ∀ j < k, gk s'.RG j = gk s.RG j := fun j hj => by unfold gk; rw [T.RG]; exact lane_old hj
  have new : gk s'.RG k = g := by unfold gk; rw [T.RG]; exact lane_new I.RG T.bd
  have cases' : ∀ j < k + 1, j < k ∨ j = k := fun j hj => by omega
  have hX : s.X < 2 ^ gi g := I.X.trans_le (Nat.pow_le_pow_right (by norm_num) T.lt)
  refine ⟨?_, fun i => ?_, ?_, ?_, ?_, ?_, ?_, fun hA => ?_⟩
  · rw [T.X, T.prev, pow_succ]; omega
  · rw [T.X, bit_new hX, I.bit]
    constructor
    · rintro (⟨j, hj, e⟩ | e)
      · exact ⟨j, by omega, by rw [old j hj]; exact e⟩
      · exact ⟨k, by omega, by rw [new, e]⟩
    · rintro ⟨j, hj, e⟩
      rcases cases' j hj with hj | rfl
      · exact Or.inl ⟨j, hj, by rw [← old j hj]; exact e⟩
      · exact Or.inr (by rw [← e, new])
  · rw [T.RG]; exact lane_lt I.RG T.bd
  · intro j hj
    have := T.lt
    rcases cases' j hj with hj | rfl
    · rw [old j hj, T.prev]; have := I.one j hj; omega
    · rw [new, T.prev]; omega
  · intro i j hij hj
    rcases cases' j hj with hj | rfl
    · rw [old j hj, old i (by omega)]; exact I.mono i j hij hj
    · rw [new, old i hij]; exact (I.one i hij).2.trans_lt T.lt
  · have e : (∑ j ∈ range k, if gfE (gk s'.RG j) = 0 then 0 else 1) = ∑ j ∈ range k, if gfE (gk s.RG j) = 0 then 0 else 1 := sum_congr rfl fun j hj => by rw [old j (mem_range.1 hj)]
    rw [T.nE, sum_range_succ, new, I.nE, e]
  · have e : (∑ j ∈ range k, if gfS (gk s'.RG j) = 0 then 0 else 1) = ∑ j ∈ range k, if gfS (gk s.RG j) = 0 then 0 else 1 := sum_congr rfl fun j hj => by rw [old j (mem_range.1 hj)]
    rw [T.nS, sum_range_succ, new, I.nS, e]
  · obtain ⟨g1, g2⟩ := I.geo fun j hj => by rw [← old j hj]; exact hA j (by omega)
    obtain ⟨g3, g4⟩ := T.geo (by rw [← new]; exact hA k (by omega))
    refine ⟨fun j hj => ?_, ?_⟩
    · rcases cases' j hj with hj | rfl
      · rw [old j hj]; exact g1 j hj
      · rw [new]; exact g3
    · have e : (fun p i => ∑ j ∈ range (k + 1), DD F C μ E (gk s'.RG j) p i) = fun p i => (∑ j ∈ range k, DD F C μ E (gk s.RG j) p i) + DD F C μ E g p i := by
        funext p i
        rw [sum_range_succ, new, sum_congr rfl fun j hj => by rw [old j (mem_range.1 hj)]]
      rw [e, add_mul, one_mul]; exact g4 _ _ g2

theorem inv1 (ht : TabOK tab) (hb : b.OKS S) (hL : Law μ S E φ) (hC : C.OK) (hF : F.OK) (H : ℕ) : ∀ k, (dS tab b C F H k).ok = true → Inv1 F C μ E (Yof S) k (dS tab b C F H k)
  | 0, _ => by
    refine ⟨by simp [dS], fun i => by simp [dS], by simp [dS], by simp, by simp, by simp [dS], by simp [dS], fun _ => ⟨by simp, ?_⟩⟩
    simpa [dS] using good_zero hF
  | k + 1, h => by
    obtain ⟨g, -, T⟩ := dstep_step ht hb hL hC hF h
    have I := inv1 ht hb hL hC hF H k T.ok
    exact inv1_step I T

/-! ### Second pass -/
/-- pointer of the record `ea` in the direction `d` -/
def kp (d ea : ℕ) : ℕ := rf ea (196 + 9 * d) 9
/-- the step `m`: direction `m % 3` of the disk `m / 3` -/
def ma (R m : ℕ) : ℕ := gk R (m / 3)
def mb (R m : ℕ) : ℕ := gk R (kp (m % 3) (ma R m))
def mi (R m : ℕ) : ℕ := nb (m % 3) (gi (ma R m))
def tS (F : Fmt) (X R : ℕ) (A : Acc) : ℕ → PS
  | 0 => ⟨true, A, 0⟩
  | m + 1 => pstep F X R (m % 3) (mi R m) (kp (m % 3) (ma R m)) (ma R m) (tS F X R A m)

theorem pairs_eq (X R : ℕ) (A : Acc) : ∀ fuel k, pairs F X R fuel k (tS F X R A (3 * k)) = tS F X R A (3 * (k + fuel))
  | 0, _ => rfl
  | fuel + 1, k => by
    rw [show 3 * (k + (fuel + 1)) = 3 * ((k + 1) + fuel) by ring, ← pairs_eq X R A fuel (k + 1)]
    have e : ∀ m, tS F X R A (m + 1) = pstep F X R (m % 3) (mi R m) (kp (m % 3) (ma R m)) (ma R m) (tS F X R A m) := fun _ => rfl
    have q0 : (3 * k) / 3 = k := by omega
    have q1 : (3 * k + 1) / 3 = k := by omega
    have q2 : (3 * k + 1 + 1) / 3 = k := by omega
    have r0 : (3 * k) % 3 = 0 := by omega
    have r1 : (3 * k + 1) % 3 = 1 := by omega
    have r2 : (3 * k + 1 + 1) % 3 = 2 := by omega
    have e3 : tS F X R A (3 * (k + 1)) = pstep F X R 2 (gi (gk R k) - 127) (rf (gk R k) 214 9) (gk R k) (pstep F X R 1 (gi (gk R k) + 128) (rf (gk R k) 205 9) (gk R k)
        (pstep F X R 0 (gi (gk R k) + 1) (rf (gk R k) 196 9) (gk R k) (tS F X R A (3 * k)))) := by
      rw [show 3 * (k + 1) = 3 * k + 1 + 1 + 1 by ring, e, e, e]
      simp only [mi, ma, q0, q1, q2, r0, r1, r2, kp, nb]; rfl
    rw [e3]; rfl

/-- turns of the two disks of the step `m` -/
def mt (R m : ℕ) : ℕ × ℕ := tr (ma R m) (mb R m)

structure Inv2 (F : Fmt) (C : Cell) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (E : Ω → PQ) (Y : Set PQ) (X R : ℕ) (A : Acc) (m : ℕ) (s : PS) : Prop where
  nc : s.nc = ∑ j ∈ range m, if X.testBit (mi R j) = true ∧ ct (j % 3) (ma R j) (mb R j) ≠ 0 then 1 else 0
  pt : ∀ j < m, X.testBit (mi R j) = true → gi (mb R j) = mi R j ∧ PairF C Y (ma R j) (mb R j) (mt R j).1 (mt R j).2
  good : ∃ v : ℝ → ℤ → ℝ, (∀ N a, Good F N A a → Good F (N + m * (2 * (F.n + 2))) s.A fun p i => a p i + v p i) ∧ ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ i,
    v p i = ∑ j ∈ range m, if X.testBit (mi R j) = true then LS F C μ E (ma R j) (mb R j) (mt R j).1 (mt R j).2 p i - CC F C μ E (j % 3) (ma R j) (mb R j) p i else 0

omit [IsProbabilityMeasure μ] in
theorem inv2_step {X R m : ℕ} {A : Acc} {s s' : PS} (I : Inv2 F C μ E Y X R A m s)
    (P : (X.testBit (mi R m) = false ∧ s' = s) ∨ (X.testBit (mi R m) = true ∧ gi (mb R m) = mi R m ∧ PairOK F C μ E Y (m % 3) (ma R m) (mb R m) (mt R m).1 (mt R m).2 s s')) :
    Inv2 F C μ E Y X R A (m + 1) s' := by
  obtain ⟨v, v1, v2⟩ := I.good
  have cases' : ∀ j < m + 1, j < m ∨ j = m := fun j hj => by omega
  rcases P with ⟨hx, e⟩ | ⟨hx, hi, P⟩
  · subst e
    refine ⟨?_, fun j hj hb => ?_, v, fun N a hN => (v1 N a hN).mono ?_, fun p hp i => ?_⟩
    · rw [sum_range_succ, ← I.nc, hx, if_neg (by simp), add_zero]
    · rcases cases' j hj with hj | rfl
      · exact I.pt j hj hb
      · exact absurd (hx.symm.trans hb) (by simp)
    · rw [add_mul]; omega
    · rw [sum_range_succ, ← v2 p hp i, hx, if_neg (by simp), add_zero]
  · obtain ⟨w, w1, w2⟩ := P.good
    refine ⟨?_, fun j hj hb => ?_, fun p i => v p i + w p i, fun N a hN => ?_, fun p hp i => ?_⟩
    · rw [sum_range_succ, ← I.nc, hx, P.nc]
      by_cases h0 : ct (m % 3) (ma R m) (mb R m) = 0 <;> simp [h0]
    · rcases cases' j hj with hj | rfl
      · exact I.pt j hj hb
      · exact ⟨hi, P.f⟩
    · have := w1 _ _ (v1 N a hN)
      simp only [add_assoc] at this
      rw [add_mul, one_mul]; exact this
    · rw [sum_range_succ, ← v2 p hp i, hx, if_pos rfl, ← w2 p hp i]

theorem inv2 (hR : Pts μ E Y) (hF : F.OK) {X R K : ℕ} {A : Acc} (hg : ∀ j < K, GR F C Y (gk R j)) (hR0 : R < 2 ^ (224 * K)) (hX0 : X.testBit 0 = false) :
    ∀ m ≤ 3 * K, (tS F X R A m).ok = true → Inv2 F C μ E Y X R A m (tS F X R A m)
  | 0, _, _ => ⟨by simp [tS], by simp, fun _ _ => 0, fun N a h => by simpa [tS] using h, by simp⟩
  | m + 1, hm, h => by
    have ga : GR F C Y (ma R m) := hg _ (by omega)
    have hb' : ∀ k, X.testBit (mi R m) = true → gi (gk R k) = mi R m → GR F C Y (gk R k) := by
      intro k hx hi
      refine hg _ ?_
      by_contra hc
      have : gk R k = 0 := lane_zero hR0 (not_lt.1 hc)
      rw [this] at hi
      have h0 : gi 0 = 0 := by unfold gi; rw [rf_eq, Nat.zero_div, Nat.zero_mod]
      rw [← hi, h0, hX0] at hx; exact absurd hx (by simp)
    have e : tS F X R A (m + 1) = pstep F X R (m % 3) (mi R m) (kp (m % 3) (ma R m)) (ma R m) (tS F X R A m) := rfl
    have P := pstep_step (C := C) hR hF e h ga (hb' _)
    generalize tS F X R A (m + 1) = s' at *
    change (X.testBit (mi R m) = false ∧ s' = _) ∨ (X.testBit (mi R m) = true ∧ gi (mb R m) = mi R m ∧ PairOK F C μ E Y (m % 3) (ma R m) (mb R m) (mt R m).1 (mt R m).2 _ s') at P
    have ok : (tS F X R A m).ok = true := by
      rcases P with ⟨-, e⟩ | ⟨-, -, P⟩
      · rw [← e]; exact h
      · exact P.ok
    have I := inv2 hR hF hg hR0 hX0 m (by omega) ok
    exact inv2_step I P
end SigmaFifteen.Num.Rg
