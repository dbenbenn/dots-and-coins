#!/usr/bin/env bash
# loop2.sh DIR TAG0 START SECS "ABS1 ABS2 ..." : rounds of adapt.py (hard triangles of TAG0 above ABS) and training (first from START.pt); certificates DIR/r*.pt
set -e; cd ~/claude/disk42-search/fifteen; export TH=${TH:-8} SLOSS=${SLOSS:-.5} REMOTE=${REMOTE:-14} NODES=${NODES:-old}; t=$2; c=$3; k=$(ls $1/r*.pt | sed 's/.*r\([0-9]*\).pt/\1/' | sort -n | tail -1); H=box/tab/h40.hard.npz
for a in $5; do k=$((k+1)); echo "=== round $k above $a $(date +%H:%M)"; ABS=$a ./py box/tab/adapt.py $1 $t; n=$1/r$k; H=$H,$t.hard.npz; HARD=$H T0=.2 T1=.04 ./py box/train2.py $1/T.pt $c.pt $4 $n; t=$n; c=$n; ./py box/tab/where.py $1/T.pt $n; ./py box/tab/kcost.py $1 | tail -1; done
