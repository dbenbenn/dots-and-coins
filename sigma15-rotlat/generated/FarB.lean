import FarData
import PkAll
import Solutions.Sigma15R.BesU
set_option autoImplicit false
set_option maxRecDepth 100000
namespace SigmaFifteen.FarR.Data
/-- the cells in use cover those of the certificate, with values at most theirs -/
theorem covE : covC SigmaFifteen.Bes.Bk.cE farE = true := by decide +kernel
theorem covJ : covC SigmaFifteen.Bes.Bk.cJ farJ = true := by decide +kernel
/-- **the bounds of the far field** -/
theorem bounds : FarBounds farC.t1 farC.t2 farC.t3 farC.B farC.E farC.J := SigmaFifteen.Bes.Pk.bounds.cover covE covJ
end SigmaFifteen.FarR.Data
