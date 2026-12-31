#!/usr/bin/env bash
# lib.sh OUT.so : machine code of the Mathlib-free modules of the pair checker, from the C files that `lake build` left in the workspace.
# Use: lake env lean --load-dynlib=OUT.so FILE.lean ; native_decide then calls it instead of the interpreter.
cd ~/claude/prove2me_workspace/.lake/build/ir/Solutions/Sigma15 && exec lake env leanc -shared -O3 -DNDEBUG -DLEAN_EXPORTING -o "$1" PrDef.c PrDefS.c PrFast.c PrHint.c PrRun.c
