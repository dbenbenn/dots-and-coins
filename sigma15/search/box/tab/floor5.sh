#!/usr/bin/env bash
# floor5.sh DIR (TRAINER=box/tab/train5.py) START NAME FLOOR [LR .00004] [N 3] [SECS 280] : train3's penalty is the square of what lies above FLOOR; a floor just below the level wanted makes it work on the maxima only (sigma15-native, 30 December)
cd ~/claude/disk42-search/fifteen; export DRAW=400000 FARX=${FARX:-.4} THIN=${THIN:-.6} MINE=12000000 CAP=10000000 BS=150 POOL=250000 MAXS=0 FLOOR=$4
P=$3 LR=${5:-.00004} PULL=${PULL:-0} T0=.02 T1=.018 bash box/tab/rounds5.sh $1 $2 1 ${6:-3} ${7:-280} -.2
