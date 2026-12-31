import Fifteen
import Lean
open Lean
run_cmd do
  let env ← getEnv
  let mut s := ""
  for (m, d) in env.header.moduleNames.zip env.header.moduleData do
    s := s ++ toString m ++ " " ++ " ".intercalate (d.imports.toList.map fun i => toString i.module) ++ "\n"
  IO.FS.writeFile "/tmp/sigma15-native/closure.txt" s
