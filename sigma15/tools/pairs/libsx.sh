#!/usr/bin/env bash
# libsx.sh OUT.so : machine code of the pair checker together with the string program, from the C files that `lake build` left in the workspace.
# Use: lake env lean --load-dynlib=OUT.so FILE.lean ; native_decide then calls it instead of the interpreter.
H=$(cd "$(dirname "$0")"; pwd)
cd ~/claude/prove2me_workspace/.lake/build/ir/Solutions/Sigma15 && exec lake env leanc -shared -O3 -DNDEBUG -DLEAN_EXPORTING -o "$1" Num.c NumS.c NumU.c PrDef.c PrDefS.c PrFast.c PrHint.c PrRun.c PrLane.c SxPNum.c SxPGeo.c SxPTan.c SxPReg.c SxPCell.c SxPStr.c SxPRun.c $H/natstub.c
