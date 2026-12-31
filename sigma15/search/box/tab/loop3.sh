#!/usr/bin/env bash
# loop3.sh DIR START K SECS "ABS1 ABS2 ..." : rounds of adapt.py (triangles of START above ABS), cost, training on beelink (round.sh) and wts.py; certificates DIR/uK.pt, DIR/u(K+1).pt, ...
set -e; cd ~/claude/disk42-search/fifteen; export TH=8 REMOTE=14 SLOSS=.5 NODES=old POOL=${POOL:-40000}; D=$1; c=$2; k=$3
for a in $5; do echo "=== u$k: from $c above $a $(date +%H:%M)"; ABS=$a STARTS=40 ./py box/tab/adapt.py $D $D/$c; ./py box/tab/kcost.py $D | rg "strings|kernel"; bash box/tab/round.sh $D $c u$k $4 ${T0:-.05} ${T1:-.02}; AB=-.2 ./py box/tab/wts.py $D $D/u$k .1; c=u$k; k=$((k+1)); done
