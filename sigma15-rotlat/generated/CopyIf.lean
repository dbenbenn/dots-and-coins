import Fine
import Tri0
import Tri1
import Tri2
import Tri3
import Tri4
import Tri5
import Tri6
import Tri7
import FarT
import SAll
import PairAll
import Solutions.Sigma15.Ex.K0
set_option maxHeartbeats 0
set_option autoImplicit false
namespace SigmaFifteen.FarR
open SigmaFifteen.Sto SigmaFifteen.Sto.Data SigmaFifteen.Sto.Cert BundoNakai
theorem covNear : coverB (l0 ++ l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 ++ l7) cert.X.size = true := by native_decide
/-- one copy of the densest packing covers any 15 points, if the constants of the far field are bounds -/
theorem copy_if (B : FarBounds Data.farC.t1 Data.farC.t2 Data.farC.t3 Data.farC.B Data.farC.E Data.farC.J) (X : Finset Plane) (hX : X.card ≤ 15) :
    ∃ f : Plane ≃ᵢ Plane, (X : Set Plane) ⊆ f '' densestPacking := by
  have H : ∀ r ∈ l0 ++ l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 ++ l7, (dat raw.tab cert).run 10 r.1 r.2 = true ∧ (dat raw.tab cert).runT 10 r.1 r.2 = true := fun r hr => by
    simp only [List.mem_append] at hr
    rcases hr with (((((((hr | hr) | hr) | hr) | hr) | hr) | hr) | hr)
    · exact t0 r hr
    · exact t1 r hr
    · exact t2 r hr
    · exact t3 r hr
    · exact t4 r hr
    · exact t5 r hr
    · exact t6 r hr
    · exact t7 r hr
  refine copy_of_store (R := raw) (I := cert) (l := runs1) rfl rfl fine ?_ Sto.Data.one pairs_all strips_all Sto.corner covNear covNear (fun r hr => (H r hr).1) (fun r hr => (H r hr).2) B Data.f23 Data.cov2 Data.f1 X hX
  have := Num.const15; norm_num at this ⊢; exact this
end SigmaFifteen.FarR
#print axioms SigmaFifteen.FarR.copy_if
