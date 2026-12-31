import Solutions.Sigma15.NumRevS
import Solutions.Sigma15.NumPair1
import Mathlib.Data.Nat.Bitwise
/-!
# The integer checker: reversal of a packed string by block swaps (proof)
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open Finset

theorem val_shl {w n s : ℕ} (hs : s ≤ n) {f : ℕ → ℕ} (h : ∀ i < n, n - s ≤ i → f i = 0) : val w n f * 2 ^ (w * s) = val w n fun i => if s ≤ i then f (i - s) else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hs
  have e1 : val w (s + m) f = val w m f := by
    unfold val; rw [add_comm s m, sum_range_add, add_eq_left]
    exact sum_eq_zero fun i hi => by rw [h _ (by have := mem_range.1 hi; omega) (by omega), zero_mul]
  rw [e1]; unfold val; rw [sum_range_add, sum_mul]
  have z : ∑ i ∈ range s, (if s ≤ i then f (i - s) else 0) * 2 ^ (w * i) = 0 := sum_eq_zero fun i hi => by rw [if_neg (by have := mem_range.1 hi; omega), zero_mul]
  dsimp only
  rw [z, zero_add]
  refine sum_congr rfl fun i _ => ?_
  rw [if_pos (by omega), Nat.add_sub_cancel_left, mul_add, pow_add]; ring
theorem val_shr' {w n s : ℕ} (hs : s ≤ n) {f : ℕ → ℕ} (hf : ∀ i < n, f i < 2 ^ w) : val w n f / 2 ^ (w * s) = val w n fun i => if i + s < n then f (i + s) else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hs
  have e1 : val w (s + m) f = val w s f + 2 ^ (w * s) * val w m fun i => f (s + i) := by
    unfold val; rw [sum_range_add, mul_sum]; congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [mul_add, pow_add]; ring
  rw [e1, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (val_lt fun i hi => hf i (by omega)), zero_add]
  unfold val; rw [add_comm s m, sum_range_add]
  have z : ∑ i ∈ range s, (if m + i + s < m + s then f (m + i + s) else 0) * 2 ^ (w * (m + i)) = 0 := sum_eq_zero fun i _ => by rw [if_neg (by omega), zero_mul]
  dsimp only
  rw [z, add_zero]
  refine sum_congr rfl fun i hi => ?_
  rw [if_pos (by have := mem_range.1 hi; omega), add_comm s i]
/-- the mask of the blocks that go up -/
theorem mask_val {w s : ℕ} (m : ℕ) : (2 ^ (w * (m * (2 * s))) - 1) / (2 ^ (w * s) + 1) = val w (m * (2 * s)) fun i => if i / s % 2 = 0 then 2 ^ w - 1 else 0 := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [val]
  symm
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 ^ (w * s) + 1 by positivity)
  have key : (val w (m * (2 * s)) fun i => if i / s % 2 = 0 then 2 ^ w - 1 else 0) * (2 ^ (w * s) + 1) + 1 = 2 ^ (w * (m * (2 * s))) := by
    induction m with
    | zero => simp [val]
    | succ m ih =>
      have e : (val w ((m + 1) * (2 * s)) fun i => if i / s % 2 = 0 then 2 ^ w - 1 else 0) =
          (val w (m * (2 * s)) fun i => if i / s % 2 = 0 then 2 ^ w - 1 else 0) + 2 ^ (w * (m * (2 * s))) * (2 ^ (w * s) - 1) := by
        have b : val w s (fun _ => 1) * (2 ^ w - 1) = 2 ^ (w * s) - 1 := by have := val_one_mul w s; omega
        rw [← b]; unfold val
        rw [Nat.succ_mul, sum_range_add, two_mul s, sum_range_add _ s s]
        congr 1
        rw [sum_eq_zero (s := range s) (f := fun x => (if (m * (s + s) + (s + x)) / s % 2 = 0 then 2 ^ w - 1 else 0) * 2 ^ (w * (m * (s + s) + (s + x)))) fun x hx => by
          rw [if_neg, zero_mul]
          have : m * (s + s) + (s + x) = s * (2 * m + 1) + x := by ring
          rw [this, Nat.mul_add_div hs, Nat.div_eq_of_lt (mem_range.1 hx)]; omega, add_zero, sum_mul, mul_sum]
        refine sum_congr rfl fun x hx => ?_
        have : m * (s + s) + x = s * (2 * m) + x := by ring
        dsimp only
        rw [if_pos (by rw [this, Nat.mul_add_div hs, Nat.div_eq_of_lt (mem_range.1 hx)]; omega), mul_add w, pow_add]; ring
      rw [e]
      have p1 : 1 ≤ 2 ^ (w * s) := Nat.one_le_two_pow
      have e2 : 2 ^ (w * ((m + 1) * (2 * s))) = 2 ^ (w * (m * (2 * s))) * (2 ^ (w * s) * 2 ^ (w * s)) := by rw [← pow_add, ← pow_add]; congr 1; ring
      rw [e2]
      generalize 2 ^ (w * (m * (2 * s))) = Q at *
      generalize 2 ^ (w * s) = q at *
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le p1
      rw [Nat.add_sub_cancel_left]
      nlinarith
  have hd : 2 ^ (w * s) + 1 ∣ 2 ^ (w * (m * (2 * s))) - 1 := Dvd.intro_left _ (by omega : (val w (m * (2 * s)) fun i => if i / s % 2 = 0 then 2 ^ w - 1 else 0) * (2 ^ (w * s) + 1) = _)
  rw [Nat.div_mul_cancel hd]; omega

theorem swp_val {w m s : ℕ} (hs : 0 < s) {f : ℕ → ℕ} (hf : ∀ i < m * (2 * s), f i < 2 ^ w) :
    swp w (2 ^ (w * (m * (2 * s))) - 1) (val w (m * (2 * s)) f) s = val w (m * (2 * s)) fun i => if i / s % 2 = 0 then f (i + s) else f (i - s) := by
  have pw : 0 < 2 ^ w := by positivity
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [swp, val]
  have hsn : s ≤ m * (2 * s) := by nlinarith
  simp only [swp, add', shl', shr', land', mul', div', one_mul]
  rw [mask_val, val_and hf fun i _ => by split <;> omega, val_shr' hsn hf, val_and (fun i _ => by split; exact hf _ (by omega); exact pw) fun i _ => by split <;> omega]
  have an : ∀ x < 2 ^ w, x &&& (2 ^ w - 1) = x := fun x hx => by rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]
  have ev : ∀ i, i / s % 2 = 0 → i < m * (2 * s) → i + s < m * (2 * s) := fun i h hi => by
    have h1 := Nat.div_add_mod i s
    have h2 := Nat.mod_lt i hs
    have h3 : i / s < m * 2 := Nat.div_lt_of_lt_mul (by rw [show s * (m * 2) = m * (2 * s) by ring]; exact hi)
    have h4 : i / s + 2 ≤ m * 2 := by omega
    have := Nat.mul_le_mul_left s h4
    rw [show s * (m * 2) = m * (2 * s) by ring] at this; rw [mul_add] at this; omega
  have od : ∀ i, i / s % 2 ≠ 0 → s ≤ i ∧ (i - s) / s % 2 = 0 := fun i h => by
    have h1 : s ≤ i := by by_contra q; rw [Nat.div_eq_of_lt (by omega)] at h; exact h rfl
    refine ⟨h1, ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
    rw [Nat.add_sub_cancel_left]; rw [Nat.add_div_left _ hs] at h; omega
  rw [val_shl hsn fun i hi hi' => ?_, val_add]
  · refine val_congr fun i hi => ?_
    by_cases h : i / s % 2 = 0
    · have : ¬ (s ≤ i ∧ (i - s) / s % 2 = 0) := fun ⟨a, b⟩ => by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le a
        rw [Nat.add_sub_cancel_left] at b; rw [Nat.add_div_left _ hs] at h; omega
      rw [if_pos h, if_pos (ev i h hi), if_pos h, an _ (hf _ (ev i h hi))]
      by_cases a : s ≤ i
      · rw [if_pos a, if_neg fun b => this ⟨a, b⟩, Nat.and_zero, zero_add]
      · rw [if_neg a, zero_add]
    · obtain ⟨a, b⟩ := od i h
      rw [if_neg h, if_neg h, if_pos a, if_pos b, Nat.and_zero, add_zero, an _ (hf _ (by omega))]
  · by_cases h : i / s % 2 = 0
    · exact absurd (ev i h hi) (by omega)
    · rw [if_neg h, Nat.and_zero]

/-- blocks of `2 ^ k s` lanes: the order of the `2 ^ k` parts of each is reversed -/
theorem swps_val {w : ℕ} : ∀ (k m : ℕ) {s : ℕ}, 0 < s → ∀ {f : ℕ → ℕ}, (∀ i < m * (2 ^ k * s), f i < 2 ^ w) → ∃ g : ℕ → ℕ, (∀ i < m * (2 ^ k * s), g i < m * (2 ^ k * s)) ∧
    (∀ q < m, ∀ a < 2 ^ k, ∀ c < s, g ((q * 2 ^ k + a) * s + c) = (q * 2 ^ k + (2 ^ k - 1 - a)) * s + c) ∧
    swps w (2 ^ (w * (m * (2 ^ k * s))) - 1) k s (val w (m * (2 ^ k * s)) f) = val w (m * (2 ^ k * s)) fun i => f (g i) := by
  intro k
  induction k with
  | zero =>
    intro m s hs f hf
    exact ⟨id, fun i hi => hi, fun q _ a ha c _ => by have : a = 0 := by simpa using ha
                                                      subst this; simp, rfl⟩
  | succ k ih =>
    intro m s hs f hf
    have e0 : m * (2 ^ (k + 1) * s) = m * (2 ^ k * (2 * s)) := by ring
    have e1 : m * (2 ^ k * (2 * s)) = (m * 2 ^ k) * (2 * s) := by ring
    rw [e0] at hf ⊢
    let t : ℕ → ℕ := fun i => if i / s % 2 = 0 then i + s else i - s
    have ht : ∀ b c, c < s → t (b * s + c) = (if b % 2 = 0 then b + 1 else b - 1) * s + c := fun b c hc => by
      have : (b * s + c) / s = b := by rw [mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt hc, add_zero]
      simp only [t, this]
      split
      · ring
      · obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
        rw [Nat.add_sub_cancel, Nat.succ_mul]; omega
    have hs1 := swp_val (w := w) (m := m * 2 ^ k) hs (f := f) (by rw [← e1]; exact hf)
    rw [← e1] at hs1
    have hs2 : (fun i => if i / s % 2 = 0 then f (i + s) else f (i - s)) = fun i => f (t i) := by funext i; simp only [t]; split <;> rfl
    rw [hs2] at hs1
    have tlt : ∀ i < m * (2 ^ k * (2 * s)), t i < m * (2 ^ k * (2 * s)) := fun i hi => by
      have h1 := Nat.div_add_mod i s
      have h2 := Nat.mod_lt i hs
      rw [show i = i / s * s + i % s by rw [mul_comm]; exact h1.symm, ht _ _ h2]
      have h3 : i / s < m * 2 ^ k * 2 := Nat.div_lt_of_lt_mul (by rw [show s * (m * 2 ^ k * 2) = m * (2 ^ k * (2 * s)) by ring]; exact hi)
      have h4 : (if i / s % 2 = 0 then i / s + 1 else i / s - 1) + 1 ≤ m * 2 ^ k * 2 := by
        clear h1 h2 ht hs1 hs2 hi; revert h3; generalize i / s = j; generalize m * 2 ^ k = c; intro h3; split <;> omega
      have := Nat.mul_le_mul_right s h4
      rw [show m * 2 ^ k * 2 * s = m * (2 ^ k * (2 * s)) by ring, Nat.succ_mul] at this; omega
    obtain ⟨g, g1, g2, g3⟩ := ih m (s := 2 * s) (by omega) (f := fun i => f (t i)) fun i hi => hf _ (tlt i hi)
    refine ⟨fun i => t (g i), fun i hi => tlt _ (g1 i hi), fun q hq a ha c hc => ?_, ?_⟩
    · dsimp only
      have ha2 : a / 2 < 2 ^ k := by rw [pow_succ] at ha; omega
      have hr : a % 2 < 2 := Nat.mod_lt _ (by norm_num)
      have c1 : a % 2 * s + c < 2 * s := by have := Nat.mul_le_mul_right s (show a % 2 ≤ 1 by omega); omega
      have w1 : (q * 2 ^ (k + 1) + a) * s + c = (q * 2 ^ k + a / 2) * (2 * s) + (a % 2 * s + c) := by
        conv_lhs => rw [← Nat.div_add_mod a 2]
        rw [pow_succ]; ring
      rw [w1, g2 q hq _ ha2 _ c1]
      have w2 : (q * 2 ^ k + (2 ^ k - 1 - a / 2)) * (2 * s) + (a % 2 * s + c) = (2 * (q * 2 ^ k + (2 ^ k - 1 - a / 2)) + a % 2) * s + c := by ring
      rw [w2, ht _ _ hc]
      congr 2
      rw [pow_succ] at ha ⊢
      have w3 : q * (2 ^ k * 2) = 2 * (q * 2 ^ k) := by ring
      rw [w3]
      generalize q * 2 ^ k = Q
      split <;> omega
    · rw [swps, mul', hs1]; exact g3

theorem revB_val {F : Fmt} (hF : F.OKw) {k : ℕ} (hk : F.n = 2 ^ k) {f : ℕ → ℕ} (hf : ∀ i < F.n, f i < 2 ^ F.w) : revB F k (val F.w F.n f) = val F.w F.n fun i => f (F.n - 1 - i) := by
  have e : F.n = 1 * (2 ^ k * 1) := by rw [hk]; ring
  obtain ⟨g, -, g2, g3⟩ := swps_val (w := F.w) k 1 (s := 1) (by norm_num) (f := f) (by rw [← e]; exact hf)
  rw [revB, hF.BN]
  rw [← e] at g3; rw [g3]
  have gi : ∀ i < F.n, g i = F.n - 1 - i := fun i hi => by have := g2 0 (by norm_num) i (by rwa [← hk]) 0 (by norm_num); simpa [hk] using this
  exact val_congr fun i hi => by rw [gi i hi]
/-- **Reversal by block swaps**: lane `i` holds `x (- (i + 1))`. -/
theorem Pk.revB {F : Fmt} (hF : F.OKw) {k : ℕ} (hk : F.n = 2 ^ k) {a M : ℕ} {x : ℤ → ℕ} (h : Pk F a x M) (hM : M < 2 ^ 63) : Pk F (Num.revB F k a) (fun i => x (-(i + 1))) M := by
  refine ⟨?_, fun i => ?_, fun i => h.le _⟩
  · conv_lhs => rw [h.eq]
    rw [revB_val hF hk fun i _ => (h.le i).trans_lt (by have := hF.big' hM; omega)]
    refine val_congr fun i hi => ?_
    rw [← h.per (-((i : ℤ) + 1))]; congr 1; omega
  · rw [← h.per]; congr 1; ring
end SigmaFifteen.Num
