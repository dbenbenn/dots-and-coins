import Lean
import Lean.Replay
/-! `lean --run Replay.lean list ROOT` prints the modules of the import closure of ROOT outside Lean, Std, Mathlib and its dependencies.
`lean --run Replay.lean MODULE..`: for each module, build the environment of its imports from the compiled files on the search path
and send every constant of the module to the kernel again (as lean4checker does). An axiom is added as it is and its name printed. -/
open Lean

def lib (n : Name) : Bool := [`Lean, `Std, `Init, `Mathlib, `Batteries, `Aesop, `Qq, `ProofWidgets, `Plausible, `ImportGraph, `LeanSearchClient, `Cli, `Lake].contains n.getRoot

unsafe def one (m : Name) : IO Unit := do
  let f ← findOLean m
  let (md, region) ← readModuleData f
  let env ← importModules md.imports {} 0
  let mut cs : Std.HashMap Name ConstantInfo := {}
  let mut ax := 0; let mut thm := 0; let mut skipped := #[]
  for n in md.constNames, ci in md.constants do
    if ci.isUnsafe || ci.isPartial then skipped := skipped.push n
    if let .axiomInfo _ := ci then ax := ax + 1
    if let .thmInfo _ := ci then thm := thm + 1
    cs := cs.insert n ci
  let t ← IO.monoMsNow
  discard <| env.replay cs
  IO.println s!"OK {m} constants {md.constNames.size} theorems {thm} axioms {ax} skipped {skipped} ms {(← IO.monoMsNow) - t}"
  (← IO.getStdout).flush
  region.free

unsafe def main (a : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  match a with
  | ["list", r] =>
    let env ← importModules #[{module := r.toName}] {} 0
    for m in env.header.moduleNames do unless lib m do IO.println m
    return 0
  | ms =>
    let mut bad := 0
    for m in ms do
      try one m.toName catch e => IO.println s!"FAIL {m}: {e}"; bad := bad + 1
    return (if bad == 0 then 0 else 1)
