#!/usr/bin/env bash
# soft.sh DIR START NAME [N] : small steps with a pull toward the start (keeps a good bulk), then means; branch and bound at the end (sigma15-native, 30 December)
cd ~/claude/disk42-search/fifteen; D=$1; c=$2; n=$3; export DRAW=400000 FARX=.4 THIN=.6 MINE=12000000 CAP=10000000 BS=150 FLOOR=-.45 POOL=250000 MAXS=20
for ((l=1;l<=${4:-2};l++)); do
P=$n${l}a LR=.00006 PULL=.006 T0=.03 T1=.02 bash box/tab/rounds.sh $D $c 1 2 300 -.2
P=$n${l}b LR=.00003 PULL=.01 T0=.02 T1=.018 bash box/tab/rounds.sh $D $n${l}a2 1 3 300 -.2
./py box/tab/avg.py $D/$n${l}m.pt $D/$n${l}a2.pt $D/$n${l}b1.pt $D/$n${l}b2.pt $D/$n${l}b3.pt
P=$n${l}c LR=.00001 PULL=.01 T0=.018 T1=.016 bash box/tab/rounds.sh $D $n${l}m 1 1 240 -.2; c=$n${l}c1; done
echo "=== final $c"; CAP=10000000 bash box/tab/bb.sh $D $D/$c -.2 280 8 | cut -c1-150
