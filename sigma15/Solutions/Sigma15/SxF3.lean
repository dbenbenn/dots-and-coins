import Solutions.Sigma15.SxF2
import Solutions.Sigma15.SxH7
/-!
# Strings of a cell, computed or stored: `ClOK`
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Sx
open MeasureTheory SigmaFourteen Finset Tile Num
open SigmaFifteen.Pr (Fs FineOK)
/-- computed strings of bins given by their pieces, however they are computed -/
theorem ClOK.compB {tab : ℕ} (ht : TabOK tab) {g : GridD} {N : ℕ} {B : List (Bb × Bool)} {C : Cell} (hC : C.OK) (hB : ∀ b ∈ B, BbOK (g.R b.1.k) b.1) : ClOK g tab (Tb.of tab) N B ⟨C, none⟩ := fun o F h => by
  unfold fineS at h
  dsimp only at h
  split_ifs at h
  · exact strCO_ok ht hC (RR := g.R) hB h
  · exact strCK_ok ht (RR := g.R) hB hC h
/-- **computed strings of good bins** -/
theorem ClOK.good {tab : ℕ} (ht : TabOK tab) {g : GridD} {N : ℕ} {L : List (BinC × Bool)} (hL : ∀ b ∈ L, b.1.Good g) {C : Cell} (hC : C.OK) : ClOK g tab (Tb.of tab) N (toB L) ⟨C, none⟩ :=
  ClOK.compB ht hC fun b hb => by
    obtain ⟨b, h, rfl⟩ := List.mem_map.1 hb
    exact BbOK.good (hL b h)
/-- computed strings, bins with the present check -/
theorem ClOK.comp {tab : ℕ} (ht : TabOK tab) {g : GridD} {N : ℕ} {L : List (BinC × Bool)} (hL : ∀ b ∈ L, b.1.chk tab g = true) {C : Cell} (hC : C.OK) : ClOK g tab (Tb.of tab) N (toB L) ⟨C, none⟩ :=
  ClOK.good ht (fun b hb => (BinC.good ht (hL b hb)).1) hC
/-- stored strings -/
theorem ClOK.stored {tab : ℕ} {tb : Tb} {g : GridD} {N : ℕ} (hN : 0 < N) {B : List (Bb × Bool)} {C : Cell} {L : List ℕ} (H : CellSP N g C (keysB B) L) : ClOK g tab tb N B ⟨C, some L⟩ := fun o F h => by
  unfold fineS at h
  dsimp only at h
  split_ifs at h with c
  obtain rfl := Option.some.inj h
  simp only [List.all_eq_true, decide_eq_true_eq] at c
  unfold FineC
  rw [List.toList_toArray, List.forall₂_map_right_iff]
  refine List.forall₂_iff_get.2 ⟨H.length_eq, fun i h1 h2 => ?_⟩
  exact Pr.stored_fine hN ((List.forall₂_iff_get.1 H).2 i h1 h2).1 (c _ (List.get_mem _ _))
#print axioms ClOK.compB
#print axioms ClOK.good
#print axioms ClOK.stored
end SigmaFifteen.Sx
