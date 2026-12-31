#!/usr/bin/env bash
# go.sh LEVELS START OUT SECS [PARTS]
set -e; cd ~/claude/disk42-search/fifteen; if [ -n "$1" ]; then TH=8 REMOTE=14 ./py box/tab/state.py apply box/tab/g1 $1 $5; fi; TH=8 SLOSS=.5 ./py box/train2.py box/tab/g1/T.pt $2 $4 $3; TH=8 SLOSS=.5 LN=${LN:-26} ./py box/tab/hard.py box/tab/g1/T.pt $3
