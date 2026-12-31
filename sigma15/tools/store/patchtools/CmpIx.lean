import Lean
open Lean
run_cmd do
  let rd (f : System.FilePath) := do let (d, _) ← readModuleData f; return d
  let a ← rd "/tmp/sigma15-native/fin/lib/StoreIx0.olean"
  let b ← rd "/home/claude/claude/disk42-search/fifteen-run/final/lib/StoreIx0.olean"
  let mut n : Nat := 0
  for (x, y) in a.constants.zip b.constants do
    unless x.name == y.name && x.type == y.type && (x.value? (allowOpaque := true)) == (y.value? (allowOpaque := true)) do throwError "differs {x.name}"
    n := n + 1
  logInfo m!"StoreIx0: {a.constants.size} and {b.constants.size} constants, {n} equal"
  let c ← rd "/tmp/sigma15-native/NS.olean"
  let d ← rd "/home/claude/claude/prove2me_workspace/.lake/build/lib/lean/Solutions/Sigma15/Ex/NS.olean"
  let mut k : Nat := 0
  for (x, y) in c.constants.zip d.constants do
    unless x.name == y.name && x.type == y.type && (x.value? (allowOpaque := true)) == (y.value? (allowOpaque := true)) do throwError "NS differs {x.name}"
    k := k + 1
  logInfo m!"NS: {c.constants.size} and {d.constants.size} constants, {k} equal"
