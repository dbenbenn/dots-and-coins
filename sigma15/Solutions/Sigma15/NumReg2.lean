import Solutions.Sigma15.NumReg
import Solutions.Sigma15.NumUnit
import Solutions.Sigma15.NumRh4
/-!
# The integer checker: one region, with the better units
-/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Num
open MeasureTheory SigmaFourteen Finset Tile Ends Arcs Rule
/-- **One region on one cell of distances**: the four strings describe the digits of `N` for the random point `E`. -/
theorem region2_sound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {tab : ℕ} {b : Box} {C : Cell} {S : Set (PQ × ℝ × ℝ)} {E : Ω → PQ} {φ : Ω → ℝ × ℝ}
    {F : Fmt} {AN : ℕ} {H : RegH} (ht : TabOK tab) (hb : b.OKS S) (hL : Law μ S E φ) (hC : C.OK) (hF : F.OK)
    (hA : annOK C AN 16384 0 = true) (hcnt : H.cnt ≤ 512) (h : region2OK tab b C F AN H = true) (h4 : s4OK F (region2 tab b C F H) = true) :
    (region2 tab b C F H).Spec F fun p i => dN μ F.n E (C.rr p) i := region2_sound' ht hb hL hC hF hA hcnt h h4
end SigmaFifteen.Num
