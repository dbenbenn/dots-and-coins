/-! # All cells of the triangle occur in a list -/
set_option autoImplicit false
namespace SigmaFifteen.Sto
/-- every `(c, c')` with `c' ≤ c < N` is in the list; row by row, so that a list of 150,000 pairs takes seconds -/
def covA (L : List (Nat × Nat)) (N : Nat) : Bool := (List.range N).all fun c =>
  let l := (L.filter fun p => Nat.beq p.1 c).map (·.2); (List.range (c + 1)).all fun c' => l.any (Nat.beq c')
def covL (L : List Nat) (N : Nat) : Bool := (List.range N).all fun c => L.any (Nat.beq c)
theorem covA_ok {L : List (Nat × Nat)} {N : Nat} (h : covA L N = true) (c c' : Nat) (h1 : c' ≤ c) (h2 : c < N) : (c, c') ∈ L := by
  simp only [covA, List.all_eq_true, List.mem_range, List.any_eq_true, Nat.beq_eq, List.mem_map, List.mem_filter] at h
  obtain ⟨x, ⟨⟨a, b⟩, ⟨m, e⟩, rfl⟩, rfl⟩ := h c h2 c' (by omega)
  exact e ▸ m
theorem covL_ok {L : List Nat} {N : Nat} (h : covL L N = true) (c : Nat) (h2 : c < N) : c ∈ L := by
  simp only [covL, List.all_eq_true, List.mem_range, List.any_eq_true, Nat.beq_eq] at h
  obtain ⟨x, m, rfl⟩ := h c h2
  exact m
end SigmaFifteen.Sto
#print axioms SigmaFifteen.Sto.covA_ok
