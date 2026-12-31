import StoreCert
open SigmaFifteen.Sto Data SigmaFifteen.Tri.K
def go : IO Unit := do
  let I := cert
  IO.println s!"chk {I.chk}, okV {okV I.X I.V runs1}"
  diags (dat raw.tab I) 10 ((List.range (I.X.size - 2)).map (· + 1))
#eval go
