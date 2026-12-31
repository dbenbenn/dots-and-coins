#!/usr/bin/env bash
# diag.sh TAG=CLASSES:a-b ... : samples near the diagonal
cd ~/claude/disk42-search/fifteen; G=/tmp/sigma15-native/gen; k=0
for a in "$@"; do T=${a%%=*}; b=${a#*=}; DIAG=${b#*:} .pyenv/bin/python3 $G/go4.py $T ${b%:*} 0 && TO=20000 $G/run2.sh Si1 $T 2>&1 | grep -v lean-cap; k=$((k+1)); echo "$k/$# $a"; done
