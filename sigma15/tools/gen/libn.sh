#!/usr/bin/env bash
# libn.sh : proto/libNew.so from the workspace files SxPHalf, SxPMrg
set -e; D=/tmp/sigma15-native/gen/proto; cd ~/claude/prove2me_workspace/.lake/build/ir/Solutions/Sigma15; lake env leanc -shared -O3 -DNDEBUG -DLEAN_EXPORTING -o $D/libNew.so $D/obj/*.o SxPHalf.c SxPMrg.c
