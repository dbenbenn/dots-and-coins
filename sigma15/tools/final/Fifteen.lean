import Final
import SAll
import PairAll
set_option maxHeartbeats 0
set_option autoImplicit false
/-- **sigma ≥ 15**: triangles (`Final`), one partner (`SAll`), pairs, strips and the corner (`PairAll`) -/
theorem SigmaFifteen.fifteen : 15 ≤ BundoNakai.sigma :=
  SigmaFifteen.Sto.Cert.fifteen_if SigmaFifteen.Sto.Data.one SigmaFifteen.Sto.pairs_all SigmaFifteen.Sto.strips_all SigmaFifteen.Sto.corner
#print axioms SigmaFifteen.fifteen
