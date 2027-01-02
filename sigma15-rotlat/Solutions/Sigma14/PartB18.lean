import Solutions.Sigma14.PartB17
/-! Part B18: rows of boxes, and boxes proved separately. -/
namespace SigmaFourteen.PartB
open Finset

theorem rowG_sound {C : ℕ → ℕ → Bool} {j : ℕ} : ∀ (l : List ℕ) (k0 : ℕ), rowG C j l k0 = true → ∀ k, k0 ≤ k → k ≤ j → ∃ h, C k h = true
  | [], k0, h, k, h1, h2 => by
    have : j < k0 := Nat.le_of_ble_eq_true h
    omega
  | a :: l, k0, h, k, h1, h2 => by
    obtain ⟨ha, hl⟩ := and'_iff.1 h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact ⟨a, ha⟩
    · exact rowG_sound l _ hl k h1 h2

/-- box number `t` of the word `AS` -/
def bw (AS t : ℕ) : ℕ := Nat.land (Nat.shiftRight AS (Nat.mul 86 t)) 77371252455336267181195263

theorem boxG_sound {C : ℕ → ℕ → Bool} {AS : ℕ} : ∀ (l : List ℕ) (t0 : ℕ), boxG C AS l t0 = true → ∀ t, t0 ≤ t → t < t0 + l.length → ∃ h, C (bw AS t) h = true
  | [], t0, _, t, h1, h2 => by simp at h2; omega
  | a :: l, t0, h, t, h1, h2 => by
    obtain ⟨ha, hl⟩ := and'_iff.1 h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact ⟨a, ha⟩
    · refine boxG_sound l _ hl t h1 ?_
      change t < t0 + 1 + l.length
      rw [List.length_cons] at h2; omega

theorem bw_zero {AS T t : ℕ} (h : AS < 2 ^ (86 * T)) (ht : T ≤ t) : bw AS t = 0 := by
  unfold bw
  change Nat.land (AS >>> (86 * t)) _ = 0
  rw [shr, Nat.div_eq_of_lt (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  exact Nat.zero_and _

section
variable {TG WF RF NF CF SF BF PF : TabF} {NI : ℕ} {Mi : ℕ → ℕ → ℕ → ℤ} {s b : ℕ → ℝ → ℝ} (T : Tabs TG WF RF NF CF SF BF PF NI Mi s b)
include T

omit T in
theorem asm_eq {AS KT z0 n0 z1 n1 z2 n2 i : ℕ} (h : asm AS KT z0 n0 z1 n1 z2 n2 i = true) :
    bw AS i = KT + z0 + n0 * 2 ^ 13 + z1 * 2 ^ 26 + n1 * 2 ^ 39 + z2 * 2 ^ 52 + n2 * 2 ^ 65 := by
  unfold asm at h
  have := Nat.eq_of_beq_eq_true h
  simp only [nadd, nshl, shl] at this
  unfold bw
  rw [this]

omit T in
theorem claim_zero {KC i j k z0 z1 n1 z2 n2 : ℕ} : Claim NF PF Mi s b KC i j k z0 0 z1 n1 z2 n2 := by
  rintro τ0 τ1 τ2 ⟨p, h1, h2, -⟩; omega

theorem boxA_sound {KC i j w h : ℕ} (hi : i < NI) (hj : j ≤ i) (hh : boxA TG WF RF NF SF BF PF KC i j w h = true) {k z0 n0 z1 n1 z2 n2 : ℕ} (hk : k ≤ j)
    (hw : w = k * 2 ^ 78 + z0 + n0 * 2 ^ 13 + z1 * 2 ^ 26 + n1 * 2 ^ 39 + z2 * 2 ^ 52 + n2 * 2 ^ 65)
    (e0 : z0 + n0 ≤ CF i) (e1 : z1 + n1 ≤ CF j) (e2 : z2 + n2 ≤ CF k) : Claim NF PF Mi s b KC i j k z0 n0 z1 n1 z2 n2 := by
  have c0 := T.cf i hi; have c1 := T.cf j (by omega); have c2 := T.cf k (by omega)
  have m13 : ∀ x, Nat.land x 8191 = x % 8192 := fun x => by rw [show (8191 : ℕ) = 2 ^ 13 - 1 by norm_num, land_mask]; norm_num
  unfold boxA at hh
  rw [m13, m13, m13, m13, m13, m13] at hh
  change box TG WF RF NF SF BF PF KC 0 i j (w >>> 78) h (w % 8192) (w >>> 13 % 8192) (w >>> 26 % 8192) (w >>> 39 % 8192) (w >>> 52 % 8192) (w >>> 65 % 8192) = true at hh
  simp only [shr] at hh
  rw [show w / 2 ^ 78 = k by omega, show w % 8192 = z0 by omega, show w / 2 ^ 13 % 8192 = n0 by omega, show w / 2 ^ 26 % 8192 = z1 by omega,
    show w / 2 ^ 39 % 8192 = n1 by omega, show w / 2 ^ 52 % 8192 = z2 by omega, show w / 2 ^ 65 % 8192 = n2 by omega] at hh
  refine chk_sound T hi hj hk ?_ 64 h z0 n0 z1 n1 z2 n2 hh e0 e1 e2
  intro q y0 l0 y1 l1 y2 l2 ha _ _ _
  have := asm_eq ha
  have hz : bw 0 q = 0 := by unfold bw; change Nat.land (0 >>> _) _ = 0; rw [Nat.zero_shiftRight]; exact Nat.zero_and _
  rw [hz] at this
  have : l0 = 0 := by omega
  subst this; exact claim_zero

/-- the statement proved by a row -/
def RowOK (NF CF PF : TabF) (Mi : ℕ → ℕ → ℕ → ℤ) (s b : ℕ → ℝ → ℝ) (KC i j : ℕ) : Prop :=
  ∀ k ≤ j, Claim NF PF Mi s b KC i j k 0 (CF i) 0 (CF j) 0 (CF k)

omit T in
theorem nod_mono {n : ℕ} (h : ∀ i < n, NF i < NF (i + 1)) : ∀ i j, i ≤ j → j ≤ n → NF i ≤ NF j := by
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ j _ ih => intro hj; exact (ih (by omega)).trans (h j (by omega)).le

theorem row_sound {KC AS i j k0 : ℕ} {l : List ℕ} (hi : i < NI) (hj : j ≤ i) (h : row TG WF RF NF CF SF BF PF KC AS i j k0 l = true)
    (hA : ∀ t, bw AS t = 0 ∨ ∃ h, boxA TG WF RF NF SF BF PF KC i j (bw AS t) h = true) : RowOK NF CF PF Mi s b KC i j := by
  intro k hk
  obtain ⟨h1, h2⟩ := and'_iff.1 h
  obtain ⟨hk0, h1⟩ := and'_iff.1 h1
  have hk0 : k0 ≤ j + 1 := Nat.le_of_ble_eq_true hk0
  rcases Nat.lt_or_ge k k0 with g | g
  · -- too short
    intro τ0 τ1 τ2 i0 i1 i2 p2 o1 o2 tr
    exfalso
    rcases or'_iff.1 h1 with h1 | h1
    · have h0 : k0 = 0 := Nat.eq_of_beq_eq_true h1
      omega
    have h1 : NF (j + 1) + NF k0 ≤ NF i := Nat.le_of_ble_eq_true h1
    obtain ⟨p, q1, q2, q3, q4⟩ := i1
    obtain ⟨p', r1, r2, r3, r4⟩ := i2
    obtain ⟨p'', s1, s2, s3, s4⟩ := i0
    have a1 := (T.side j (by omega)).hP (2 * p + 1)
    have a2 := (T.side k (by omega)).hP (2 * p' + 1)
    have n1 := T.nod j (by omega)
    have n2 := T.nod k (by omega)
    have a1' : (dl (PF j) (2 * p + 1) : ℝ) ≤ NF (j + 1) - NF j := by
      rw [← Nat.cast_sub n1.1.le]; exact_mod_cast a1
    have a2' : (dl (PF k) (2 * p' + 1) : ℝ) ≤ NF (k + 1) - NF k := by
      rw [← Nat.cast_sub n2.1.le]; exact_mod_cast a2
    have a0 : (0:ℝ) ≤ dl (PF i) (2 * p'') := Nat.cast_nonneg _
    have m := nod_mono (fun i hi => (T.nod i hi).1) (k + 1) k0 g (by omega)
    have : (NF (j + 1) + NF (k + 1) : ℝ) ≤ NF i := by exact_mod_cast (Nat.add_le_add_left m _).trans h1
    linarith
  · obtain ⟨hh, hC⟩ := rowG_sound l k0 h2 k g hk
    refine chk_sound T hi hj hk ?_ 64 hh 0 _ 0 _ 0 _ hC (by omega) (by omega) (by omega)
    intro q z0 n0 z1 n1 z2 n2 ha e0 e1 e2
    have e := asm_eq ha
    rw [show Nat.shiftLeft k 78 = k * 2 ^ 78 from shl k 78] at e
    rcases hA q with h0 | ⟨h', h0⟩
    · rw [h0] at e
      have : n0 = 0 := by omega
      subst this; exact claim_zero
    · exact boxA_sound T hi hj h0 hk e e0 e1 e2
end
end SigmaFourteen.PartB
