#!/usr/bin/env bash
cd ~/claude/disk42-search/fifteen; G=/tmp/sigma15-native/gen; T=$1; .pyenv/bin/python3 $G/pr.py "$@"; EVT=Ev3.t $G/run3.sh Si1 $T 2>&1 | rg error; shift 4; sort -n $G/$T.*.out | awk '{printf "%.7f %.7f k %s | %.1f s dl %s rs %s max %s\n",($2-$3)/2^28,($2+$3)/2^28,$4,$5/1e6,$7,$9,$10}' | paste - <(printf '%s\n' "$@")
