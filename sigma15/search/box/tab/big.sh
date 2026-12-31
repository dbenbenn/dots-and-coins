#!/usr/bin/env bash
# big.sh DIR START.. : rounds with larger steps than auto.sh, for a table with many new peaks (sigma15-native, 30 December)
cd ~/claude/disk42-search/fifteen; D=$1; c=$2; export DRAW=400000 FARX=.4 THIN=.6 MINE=12000000 CAP=10000000 BS=150 FLOOR=-.55 POOL=250000 MAXS=20
P=x LR=.0002 PULL=0 T0=.03 T1=.02 bash box/tab/rounds.sh $D $c 1 2 280 -.2
P=y LR=.00008 PULL=.008 T0=.02 T1=.018 bash box/tab/rounds.sh $D x2 1 2 280 -.2
P=z LR=.00003 PULL=.015 T0=.02 T1=.018 bash box/tab/rounds.sh $D y2 1 2 240 -.2
