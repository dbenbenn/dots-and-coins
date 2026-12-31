#!/usr/bin/env bash
# loop4.sh DIR START K SECS "LAMBDA1 LAMBDA2 ..." : rounds of adapt2.py (weights from START), cost, training on bosgame (lround.sh) and wts.py; certificates DIR/uK.pt, DIR/u(K+1).pt, ...
set -e; cd ~/claude/disk42-search/fifteen; export TSOFT=${TSOFT:-.2} TH=8 LR=${LR:-.0015} REMOTE=${REMOTE:-0} SLOSS=.5 NODES=old POOL=${POOL:-40000}; D=$1; c=$2; k=$3
for a in $5; do echo "=== u$k: from $c lambda $a $(date +%H:%M)"; ./py box/tab/adapt2.py $D $D/$c $a; ./py box/tab/kcost.py $D | rg "kernel"; bash box/tab/lround.sh $D $c u$k $4 ${T0:-.05} ${T1:-.02} | rg -v "corners, mean"; ./py box/tab/wts.py $D $D/u$k .1 ; c=u$k; k=$((k+1)); done
