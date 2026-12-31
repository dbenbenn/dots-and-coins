import Solutions.Sigma15.SxSpec
/-!
# Records of the string program: the hint behind an end
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Sx
open SigmaFifteen.Num hiding Fmt posE endP endOK
open SigmaFifteen.NF (endP endOK)

/-- a hint with the given fields -/
theorem hint_mk {a : ℕ} (ha : a < 8192) (t : L4 BT) : ∃ h, HintOf a t h := by
  have h0e : h0 = 134217728 := rfl
  have b0 := t.a.v_le; have b1 := t.x.v_le; have b2 := t.y.v_le; have b3 := t.z.v_le
  obtain ⟨n0, e0⟩ : ∃ n : ℕ, (n : ℤ) = t.a.v + 134217728 := ⟨(t.a.v + 134217728).toNat, by unfold BT at *; omega⟩
  obtain ⟨n1, e1⟩ : ∃ n : ℕ, (n : ℤ) = t.x.v + 134217728 := ⟨(t.x.v + 134217728).toNat, by unfold BT at *; omega⟩
  obtain ⟨n2, e2⟩ : ∃ n : ℕ, (n : ℤ) = t.y.v + 134217728 := ⟨(t.y.v + 134217728).toNat, by unfold BT at *; omega⟩
  obtain ⟨n3, e3⟩ : ∃ n : ℕ, (n : ℤ) = t.z.v + 134217728 := ⟨(t.z.v + 134217728).toNat, by unfold BT at *; omega⟩
  unfold BT at *
  refine ⟨a + 2 ^ 13 * (n0 + 2 ^ 28 * (n1 + 2 ^ 28 * (n2 + 2 ^ 28 * n3))), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  all_goals (rw [h0e]; simp only [fld, shr', mod']; omega)

theorem max3 (a b : ℕ) : nmax (nmax a b) 1 = max (max a b) 1 := by rw [nmax_eq, nmax_eq]

theorem neg_iff {B : ℕ} (a : I B) : (a.x < 0) ↔ a.v < 0 := by rw [Int64.lt_iff_toInt_lt]; rfl

theorem mkEn_ok {a h k : ℕ} {t : L4 BT} (H : HintOf a t h) (hk : (mkEn a t k).k ≠ 0) : a < 8192 ∧ 1 ≤ k ∧ EnOK (mkEn a t k) h k := by
  have h0e : h0 = 134217728 := rfl
  have H0e : H0 = 4096 * 134217728 := by decide
  have bw : BT ≤ W63 := by decide
  obtain ⟨ha, lt, e0, e1, e2, e3⟩ := H
  rw [h0e] at e0 e1 e2 e3
  have s : NF.STEP = STEP := rfl
  unfold mkEn at hk ⊢
  simp only [I.abs_eq _ bw, neg_iff] at hk ⊢
  have A1 : ∀ x : ℕ, adist x 134217728 = ((x : ℤ) - 134217728).natAbs := fun x => by simp only [adist, add', sub']; omega
  obtain ⟨c, ec⟩ : ∃ c, c = if t.a.v < 0 then a * STEP - 4096 * t.a.v.natAbs else a * STEP + 4096 * t.a.v.natAbs := ⟨_, rfl⟩
  rw [← ec] at hk ⊢
  by_cases hc : k = 0 ∨ 8192 ≤ a ∨ c < 4096 * t.x.v.natAbs + 4096 * t.y.v.natAbs + 4096 * t.z.v.natAbs + k
  · rw [if_pos hc] at hk; exact absurd rfl hk
  rw [if_neg hc]
  clear hk
  have hc' : k ≠ 0 ∧ a < 8192 ∧ 4096 * t.x.v.natAbs + 4096 * t.y.v.natAbs + 4096 * t.z.v.natAbs + k ≤ c := by omega
  have c1 : (c : ℤ) = ((a * STEP : ℕ) : ℤ) + 4096 * t.a.v := by
    generalize a * STEP = z at *
    split at ec <;> omega
  refine ⟨hc'.2.1, by omega, ?_⟩
  have ez : (h % 8192) * NF.STEP = a * STEP := by rw [ha, s]
  have K : endOK h k = true ∧ endP h k = (⟨(((c : ℤ) - 4096 * t.z.v).toNat), (((c : ℤ) + 4096 * t.z.v).toNat), 4096 * t.z.v.natAbs, max (max (4096 * t.x.v.natAbs) (4096 * t.y.v.natAbs)) 1,
      min (4096 * t.x.v.natAbs) (4096 * t.y.v.natAbs), c - (4096 * t.x.v.natAbs + 4096 * t.y.v.natAbs + 4096 * t.z.v.natAbs + k),
      c + (4096 * t.x.v.natAbs + 4096 * t.y.v.natAbs + 4096 * t.z.v.natAbs + k)⟩ : EndP) := by
    unfold endOK endP
    simp only [add', mul', sub', mod', ez, h0e, H0e, A1, ← e1, ← e2, ← e3, Bool.and_eq_true, Nat.ble_eq, nmax_eq, nmin_eq, EndP.mk.injEq]
    generalize a * STEP = z at *
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  split
  · exact ⟨K.1, lt, rfl, by rw [K.2]; rename_i hv; clear K ez e1 e2 e3 e0; refine EndP.mk.injEq .. |>.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | omega | (dsimp only; omega), by rw [h0e]; exact e1, by rw [h0e]; exact e2, by rw [h0e]; exact e3⟩
  · exact ⟨K.1, lt, rfl, by rw [K.2]; rename_i hv; clear K ez e1 e2 e3 e0; refine EndP.mk.injEq .. |>.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | omega | (dsimp only; omega), by rw [h0e]; exact e1, by rw [h0e]; exact e2, by rw [h0e]; exact e3⟩
theorem mkEn_a (a : ℕ) (t : L4 BT) (k : ℕ) : (mkEn a t k).k ≠ 0 → (mkEn a t k).k = k := by
  unfold mkEn; dsimp only
  split_ifs <;> intro h <;> first | rfl | exact absurd rfl h
end SigmaFifteen.Sx
