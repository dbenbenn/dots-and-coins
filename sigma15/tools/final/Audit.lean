import Fifteen
import Lean
open Lean Elab Command
#check @SigmaFifteen.fifteen
#print BundoNakai.sigma
run_cmd do
  let ax ← liftCoreM (collectAxioms ``SigmaFifteen.fifteen)
  let (n, o) := ax.toList.partition fun a => (a.toString.splitOn "native_decide").length > 1
  logInfo m!"native_decide axioms: {n.length}; others: {o}"
  let env ← getEnv
  let mut bad := #[]
  for a in n do
    match env.find? a with
    | some (.axiomInfo i) => unless i.type.isAppOf ``Eq do bad := bad.push a
    | _ => bad := bad.push a
  logInfo m!"native axioms that are not an equation: {bad}"
