#!/usr/bin/env bash
G=/tmp/sigma15-native/gen; cd ~/claude/prove2me_workspace; P=$(lake env printenv LEAN_PATH); F=$G/Tn_$1.lean; cp $G/Tn_.t $F
JOBS=$G/$1 LEAN_PRIORITY=8 LEAN_PATH=$P timeout ${TO:-550} lean --load-dynlib=$G/proto/libNew.so $F 2>&1 | head -${HD:-90}
