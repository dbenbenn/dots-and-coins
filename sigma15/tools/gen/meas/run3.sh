#!/usr/bin/env bash
# run2.sh NAME TAG : ${EVT:-Ev2.t} with the program NAME (proto/libNAME.so) on TAG.0 .. TAG.3 at once
G=/tmp/sigma15-native/gen; cd ~/claude/prove2me_workspace; P=$(lake env printenv LEAN_PATH)
for p in 0 1 2 3; do F=$G/Ev_$2_$p.lean; sed s/NAME/$1/g $G/${EVT:-Ev2.t} > $F; (JOBS=$G/$2.$p LEAN_PRIORITY=8 LEAN_PATH=$P:$G/proto timeout ${TO:-550} lean --load-dynlib=$G/proto/lib$1.so $F 2>&1 | head -5; rm -f $F) & done; wait
