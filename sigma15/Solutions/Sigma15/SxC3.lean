import Solutions.Sigma15.SxC2
/-!
# Records of the string program: the search of a range
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Sx
open SigmaFifteen.Num hiding Fmt posE endP endOK sq
open SigmaFifteen.NF.Rg
open SigmaFifteen.Num.Rg (Yof Pts nb)
open MeasureTheory SigmaFourteen Arcs Ends Tile
open SigmaFifteen.NF (Fmt posE endP endOK)
variable {tab : ℕ} {b : Box} {C : Cell} {S : Set (PQ × ℝ × ℝ)} {F : Fmt} {idx : ℕ}

theorem crudeOf_ok (hF : F.OK) (ht : TabOK tab) (hb : b.OKS S) (hC : C.OK) (hi : idx < 16384) (ha : annIn C idx = true) (x : Option (ℕ × ℕ × ℕ × ℕ × Bool)) :
    (crudeOf tab b C idx x).kind = 9 ∨ RcOK F C S idx (crudeOf tab b C idx x) := by
  rcases x with _ | ⟨ol, il, ir, or', inn⟩
  · exact Or.inl rfl
  · exact cruRec_ok hF ht hb hC hi ha ol il ir or' inn
theorem crude_ok (hF : F.OK) (ht : TabOK tab) (hb : b.OKS S) (hC : C.OK) (hi : idx < 16384) (ha : annIn C idx = true) (a0 : ℕ) :
    (crude tab b C idx a0).kind = 9 ∨ RcOK F C S idx (crude tab b C idx a0) :=
  crudeOf_ok hF ht hb hC hi ha (crudeS tab b C idx a0)
end SigmaFifteen.Sx
