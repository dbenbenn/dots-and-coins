#!/usr/bin/env bash
# lib.sh NAME VARIANT : compiles NAME.lean to an olean and a library
set -e; cd /tmp/sigma15-native/gen/proto; python3 mk.py $2 $1; D=$PWD; cd ~/claude/prove2me_workspace
lake env lean -R $D -o $D/$1.olean -c $D/$1.c $D/$1.lean
cd .lake/build/ir/Solutions/Sigma15; H=~/claude/disk42-search/fifteen/lean/native/pairs
cd ~/claude/prove2me_workspace/.lake/build/ir/Solutions/Sigma15 && lake env leanc -shared -O3 -DNDEBUG -DLEAN_EXPORTING -o $D/lib$1.so Num.c NumS.c NumU.c PrDef.c PrDefS.c PrFast.c PrHint.c PrRun.c SxPNum.c SxPGeo.c SxPTan.c SxPReg.c SxPCell.c SxPStr.c SxPRun.c $D/$1.c $H/natstub.c
