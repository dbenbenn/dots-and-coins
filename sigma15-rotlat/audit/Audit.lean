import RotFifteen
-- the statement, spelled out once more, against the definitions of the published bundle
example : ∀ X : Finset BundoNakai.Plane, X.card ≤ 15 →
    ∃ f : BundoNakai.Plane ≃ᵢ BundoNakai.Plane, (X : Set BundoNakai.Plane) ⊆ f '' BundoNakai.densestPacking :=
  exists_copy_of_densestPacking_of_card_le_fifteen
#check @exists_copy_of_densestPacking_of_card_le_fifteen
#print BundoNakai.Plane
#print BundoNakai.densestPacking
#print axioms exists_copy_of_densestPacking_of_card_le_fifteen
