#!/usr/bin/env bash
# run.sh TAG : Ev.lean on TAG.0 .. TAG.3 at once
for p in 0 1 2 3; do cp /tmp/sigma15-native/gen/Ev.lean /tmp/sigma15-native/gen/Ev$p.lean; done; cd ~/claude/prove2me_workspace
for p in 0 1 2 3; do (JOBS=/tmp/sigma15-native/gen/$1.$p LEAN_PRIORITY=8 timeout 550 lake env lean --load-dynlib=/tmp/sigma15-native/e/libsx2.so /tmp/sigma15-native/gen/Ev$p.lean 2>&1 | head -5) & done; wait
