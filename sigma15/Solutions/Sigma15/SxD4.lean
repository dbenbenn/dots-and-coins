import Solutions.Sigma15.SxSpec
/-!
# `SpecCell`: the disks of a cell and their neighbors
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Sx
open SigmaFifteen.Num hiding Fmt posE endP endOK
open SigmaFifteen.Num.Rg (nb)

theorem mapM_get {α β : Type} (f : α → Option β) : ∀ (L : List α) (M : List β), L.mapM f = some M →
    M.length = L.length ∧ ∀ (k : ℕ) (d : β), M[k]? = some d → ∃ x : α, L[k]? = some x ∧ f x = some d
  | [], M, h => by
    have : M = [] := by simpa using h.symm
    subst this; simp
  | a :: L, M, h => by
    rw [List.mapM_cons] at h
    cases e : f a with
    | none => rw [e] at h; exact absurd h (by simp)
    | some y =>
      cases e' : L.mapM f with
      | none => rw [e, e'] at h; exact absurd h (by simp)
      | some M' =>
        rw [e, e'] at h
        have : y :: M' = M := by simpa using h
        subst this
        obtain ⟨h1, h2⟩ := mapM_get f L M' e'
        refine ⟨by simp [h1], fun k d hk => ?_⟩
        cases k with
        | zero => exact ⟨a, rfl, by rw [e]; simpa using hk⟩
        | succ k => exact h2 k d (by simpa using hk)

theorem mkDi_nbr {L : List ℕ} {idx : ℕ} {d : Di} (h : mkDi L idx = some d) (q : ℕ) (hq : q < 3) : nbr d q = L.idxOf (nb q idx) := by
  unfold mkDi at h
  cases e : Dk.of idx with
  | none => rw [e] at h; exact absurd h (by simp)
  | some D =>
    rw [e] at h
    have h := Option.some.inj h
    subst h
    interval_cases q <;> rfl

theorem disks_mem (C : Cell) (i : ℕ) : i ∈ disks C ↔ i < 16384 ∧ annIn C i = true ∧ annLo C i = false := by
  unfold disks; rw [List.mem_filter, List.mem_range]; simp
theorem disks_nodup (C : Cell) : (disks C).Nodup := List.Nodup.filter _ List.nodup_range

theorem cell_aux {C : Cell} {L : List ℕ} {ds : List Di} (hn : L.Nodup) (hm : ∀ i, i ∈ L ↔ i < 16384 ∧ annIn C i = true ∧ annLo C i = false) (e' : L.mapM (mkDi L) = some ds) :
    ds.toArray.size = L.length ∧ (∀ (k : ℕ) (d : Di), ds.toArray[k]? = some d → ∃ idx, L[k]? = some idx ∧ mkDi L idx = some d) ∧
    CellOK C L fun k q => match ds.toArray[k]? with | some d => nbr d q | none => ds.toArray.size := by
  obtain ⟨h1, h2⟩ := mapM_get _ _ _ e'
  have h2' : ∀ (k : ℕ) (d : Di), ds.toArray[k]? = some d → ∃ idx, L[k]? = some idx ∧ mkDi L idx = some d := fun k d hk => h2 k d (by simpa using hk)
  refine ⟨by simpa using h1, h2', ⟨hn, fun i hi => ⟨((hm i).1 hi).1, ((hm i).1 hi).2.1⟩, fun i hi ha hn => ?_, ?_⟩⟩
  · by_contra hl
    exact hn ((hm i).2 ⟨hi, ha, by simpa using hl⟩)
  · intro k hk q hq
    have hk' : k < ds.toArray.size := by simpa [h1] using hk
    obtain ⟨idx, i1, i2⟩ := h2' k _ (Array.getElem?_eq_getElem hk')
    have i3 : L[k] = idx := by rw [List.getElem?_eq_getElem hk] at i1; exact Option.some.inj i1
    have key : (match ds.toArray[k]? with | some d => nbr d q | none => ds.toArray.size) = L.idxOf (nb q L[k]) := by
      rw [Array.getElem?_eq_getElem hk', i3]; exact mkDi_nbr i2 q hq
    refine ⟨?_, ?_⟩
    · intro h'
      have h'' : L.idxOf (nb q L[k]) < L.length := key ▸ h'
      have := List.getElem_idxOf h''
      simp only [key]; exact this
    · intro h' hmem
      have := List.idxOf_lt_length_iff.2 hmem
      rw [← key] at this
      exact absurd this (not_lt.2 h')

theorem specCell : SpecCell := by
  intro C cd h
  have hn := disks_nodup C
  have hm := disks_mem C
  unfold Cd.of at h
  generalize disks C = L at *
  dsimp only at h
  cases e : Ce.of C with
  | none => rw [e] at h; exact absurd h (by simp)
  | some c =>
    cases e' : L.mapM (mkDi L) with
    | none => rw [e, e'] at h; exact absurd h (by simp)
    | some ds =>
      rw [e, e'] at h
      have h := Option.some.inj h
      subst h
      exact ⟨rfl, cell_aux hn hm e'⟩
#print axioms specCell
end SigmaFifteen.Sx
