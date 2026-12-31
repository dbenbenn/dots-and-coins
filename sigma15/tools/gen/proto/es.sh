#!/usr/bin/env bash
# es.sh TAG NAME... : strings of the jobs TAG.0-3 with each program (one after the other), 4 processes
D=/tmp/sigma15-native/gen/proto; T=$1; shift; cd ~/claude/prove2me_workspace; P=$(lake env printenv LEAN_PATH)
for N in "$@"; do sed s/NAME/$N/g $D/Es.t > $D/Es_$N.lean
for p in 0 1 2 3; do cp $D/Es_$N.lean $D/Es_$N$p.lean; (JOBS=$D/$T.$p LEAN_PRIORITY=8 LEAN_PATH=$P:$D timeout ${TO:-500} lean --load-dynlib=$D/lib$N.so $D/Es_$N$p.lean 2>&1 | head -2)& done; wait; done
