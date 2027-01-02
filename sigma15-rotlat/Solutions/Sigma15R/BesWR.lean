import Solutions.Sigma15R.BesW
import Solutions.Sigma15R.PrB
/-! # The waves of part C with real coefficients -/
set_option autoImplicit false
noncomputable section
namespace SigmaFifteen.Bes
open SigmaFifteen.FarR
/-- the waves of a list of data -/
def wavesR (l : List WD) : List Wave := l.map fun w => ⟨w.a, w.b, w.m, (w.C : ℝ) / 2 ^ 30, (w.D : ℝ) / 2 ^ 30⟩
end SigmaFifteen.Bes
