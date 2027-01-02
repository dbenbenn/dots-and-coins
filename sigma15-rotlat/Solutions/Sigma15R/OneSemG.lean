import Solutions.Sigma15R.OneSemF
/-! # One far partner: semantics of the program, part G (the loop `parts` over the partners) -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.FarR.OneB
open SigmaFourteen SigmaFourteen.Rotlat SigmaFifteen I64

/-- the Geo of the partner `j` on the box `b` -/
def Gp (n : Nd) (V1 V2 U1 U2 : I64 5120) (b : Bx) (j : ℕ) : Geo :=
  geoOf n V1 V2 U1 U2 (add b.x0 (offX j)) (add b.x1 (offX j)) (add b.y0 (offY j)) (add b.y1 (offY j))

theorem bitJ_ne {j : ℕ} (hj : j < 7) : bitJ j ≠ 0 := by
  interval_cases j <;> decide

theorem offX0 : (offX 0).z = 0 := rfl
theorem offY0 : (offY 0).z = 0 := rfl

theorem parts_zero' (n : Nd) (V1 V2 U1 U2 : I64 5120) (b : Bx) (mask : UInt8) (s : St) : parts n V1 V2 U1 U2 b mask 0 s = some s := rfl
/-- the small box of the partner `0` -/
def smOf (b : Bx) (j : Nat) : Option (I64 8192 × I64 8192 × I64 8192 × I64 8192) :=
  if j = 0 && b.x1.z ≤ 4096 then (match ofI? 8192 (by decide) b.x0.z, ofI? 8192 (by decide) b.x1.z, ofI? 8192 (by decide) b.y0.z, ofI? 8192 (by decide) b.y1.z with
      | some x0, some x1, some y0, some y1 => some (x0, x1, y0, y1)
      | _, _, _, _ => none) else none
theorem smOf_ok (b : Bx) (j : Nat) : ∀ x0' x1' y0' y1', smOf b j = some (x0', x1', y0', y1') →
    x0'.z = (add b.x0 (offX j)).z ∧ x1'.z = (add b.x1 (offX j)).z ∧ y0'.z = (add b.y0 (offY j)).z ∧ y1'.z = (add b.y1 (offY j)).z := by
  intro x0' x1' y0' y1' e
  unfold smOf at e
  split_ifs at e with h0
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
    obtain ⟨rfl, _⟩ := h0
    simp only [z_add, offX0, offY0, add_zero]
    split at e
    · rename_i a b c d ha hb hc hd
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      exact ⟨z_ofI? ha, z_ofI? hb, z_ofI? hc, z_ofI? hd⟩
    · cases e

set_option maxHeartbeats 4000000 in
theorem parts_succ' (n : Nd) (V1 V2 U1 U2 : I64 5120) (b : Bx) (mask : UInt8) (j : Nat) (s : St) : parts n V1 V2 U1 U2 b mask (j+1) s =
    (if mask &&& bitJ j = 0 then parts n V1 V2 U1 U2 b mask j s else
    match part n V1 V2 U1 U2 (add b.x0 (offX j)) (add b.x1 (offX j)) (add b.y0 (offY j)) (add b.y1 (offY j)) (smOf b j) (bitJ j) s with
    | none => none
    | some s => parts n V1 V2 U1 U2 b mask j s) := rfl

theorem parts_ok (Ok : ℝ → ℝ → Prop) {n : Nd} (hn : NdOK n) {V1 V2 U1 U2 : I64 5120} {b : Bx} {mask : UInt8} (hx : b.x0.z ≤ b.x1.z) (hy : b.y0.z ≤ b.y1.z) :
    ∀ j ≤ 7, ∀ (s : St) (res : Option St), (∀ j' < 7, (j ≤ j' ∨ mask &&& bitJ j' = 0) → PartOK Ok (Gp n V1 V2 U1 U2 b j') s (bitJ j')) →
      parts n V1 V2 U1 U2 b mask j s = res →
      (res = none → ∃ j' < 7, (Gp n V1 V2 U1 U2 b j').Kill) ∧ (∀ s', res = some s' → (∀ j' < 7, PartOK Ok (Gp n V1 V2 U1 U2 b j') s' (bitJ j')) ∧ Stab s s') := by
  intro j
  induction j with
  | zero =>
    intro _ s res hP h
    rw [parts_zero'] at h; subst h
    exact ⟨(fun e => by cases e), fun s' e => by cases e; exact ⟨fun j' hj' => hP j' hj' (Or.inl (Nat.zero_le _)), Stab.refl _⟩⟩
  | succ j ih =>
    intro hj s res hP h
    rw [parts_succ'] at h
    by_cases hm : mask &&& bitJ j = 0
    · rw [if_pos hm] at h
      exact ih (by omega) s res (fun j' hj' k => by
        rcases k with k | k
        · rcases Nat.lt_or_ge j' (j + 1) with l | l
          · have : j' = j := by omega
            subst this; exact hP _ hj' (Or.inr hm)
          · exact hP _ hj' (Or.inl l)
        · exact hP _ hj' (Or.inr k)) h
    · rw [if_neg hm] at h
      cases hpart : part n V1 V2 U1 U2 (add b.x0 (offX j)) (add b.x1 (offX j)) (add b.y0 (offY j)) (add b.y1 (offY j)) (smOf b j) (bitJ j) s with
      | none =>
        rw [hpart] at h; subst h
        have k := part_ok Ok hn (by simp only [z_add]; omega) (by simp only [z_add]; omega) (bitJ_ne (by omega)) (smOf_ok b j) hpart
        exact ⟨fun _ => ⟨j, by omega, k.1 rfl⟩, fun s' e => (by cases e)⟩
      | some s1 =>
        rw [hpart] at h
        have k := part_ok Ok hn (by simp only [z_add]; omega) (by simp only [z_add]; omega) (bitJ_ne (by omega)) (smOf_ok b j) hpart
        obtain ⟨k1, k2⟩ := k.2 s1 rfl
        have r := ih (by omega) s1 res (fun j' hj' l => by
          rcases Nat.lt_or_ge j' (j + 1) with l' | l'
          · rcases l with l | l
            · have : j' = j := by omega
              subst this; exact k1
            · exact (hP j' hj' (Or.inr l)).stab k2
          · exact (hP j' hj' (Or.inl l')).stab k2) h
        exact ⟨r.1, fun s' e => ⟨(r.2 s' e).1, k2.trans (r.2 s' e).2⟩⟩
end SigmaFifteen.FarR.OneB
