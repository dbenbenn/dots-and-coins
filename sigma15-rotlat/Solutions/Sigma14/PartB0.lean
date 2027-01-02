/-! Part B0: selection trees for the data tables. -/
namespace SigmaFourteen.PartB
/-- one bit of a selection tree -/
noncomputable def tb (b g x y : Nat) : Nat := @Bool.rec (fun _ => Nat) x y (Nat.beq (Nat.land (Nat.shiftRight g b) (nat_lit 1)) (nat_lit 1))
end SigmaFourteen.PartB
