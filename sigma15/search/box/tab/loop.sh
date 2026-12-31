#!/usr/bin/env bash
# loop.sh DIR TAG0 N SECS TARGET : N rounds of adapt.py and training; TAG0 -> DIR/r1, r2, ... (certificates DIR/r*.pt, hard triangles DIR/r*.hard.npz)
set -e; cd ~/claude/disk42-search/fifteen; export TH=${TH:-8} SLOSS=${SLOSS:-.5} REMOTE=${REMOTE:-14}; t=$2; H=cert/wB.hard.npz,$2.hard.npz
s=$(ls $1/r*.pt 2>/dev/null | sed 's/.*r\([0-9]*\).pt/\1/' | sort -n | tail -1); s=${s:-0}
for k in $(seq $((s+1)) $((s+$3))); do echo "=== round $k"; ./py box/tab/adapt.py $1 $t $5; n=$1/r$k; HARD=$H,$t.hard.npz ./py box/train2.py $1/T.pt $t.pt $4 $n; H=$H,$n.hard.npz; t=$n; LN=12 ./py box/tab/hard.py $1/T.pt $n; ./py box/tab/kcost.py $1 | tail -1; done
