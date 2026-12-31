#!/usr/bin/env bash
# lround.sh DIR START TAG SECS T0 T1 : training on bosgame (8 threads, train3.py: 5 times faster than train2.py)
set -e; cd ~/claude/disk42-search/fifteen; D=$1; H=box/tab/h40.hard.npz; for f in $D/*.hard.npz; do H=$H,$f; done
TH=8 OMP_NUM_THREADS=8 SLOSS=.5 NODES=old POOL=${POOL:-40000} T0=$5 T1=$6 HARD=$H nice -n 10 ./py -u ${TRAINER:-box/tab/train3.py} $D/T.pt $D/$2.pt $4 $D/$3; TH=8 ./py box/tab/where.py $D/T.pt $D/$3; TH=8 ./py box/tab/split.py $D $D/$3 ${AB:-0}
