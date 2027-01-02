import CopyIf
import FarB
/-- **One turned copy for fifteen points**: every set of at most 15 points is covered by the (open) unit disks of one turned and shifted copy of the densest packing -/
theorem exists_copy_of_densestPacking_of_card_le_fifteen (X : Finset BundoNakai.Plane) (hX : X.card ≤ 15) :
    ∃ f : BundoNakai.Plane ≃ᵢ BundoNakai.Plane, (X : Set BundoNakai.Plane) ⊆ f '' BundoNakai.densestPacking :=
  SigmaFifteen.FarR.copy_if SigmaFifteen.FarR.Data.bounds X hX
#print axioms exists_copy_of_densestPacking_of_card_le_fifteen
