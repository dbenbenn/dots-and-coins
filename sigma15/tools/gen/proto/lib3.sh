#!/usr/bin/env bash
# lib2.sh NAME TIGHT TOL DM LG
set -e; cd /tmp/sigma15-native/gen/proto; python3 mk3.py "$@"; D=$PWD; H=~/claude/disk42-search/fifteen/lean/native/pairs; cd ~/claude/prove2me_workspace
lake env lean -R $D -o $D/$1.olean -c $D/$1.c $D/$1.lean
cd .lake/build/ir/Solutions/Sigma15 && lake env leanc -shared -O3 -DNDEBUG -DLEAN_EXPORTING -o $D/lib$1.so $D/obj/*.o $D/$1.c
