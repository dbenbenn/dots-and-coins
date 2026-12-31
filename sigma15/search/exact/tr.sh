#!/usr/bin/env bash
# tr.sh T.pt START.pt SECS OUT CUT [NODES]
cd $(dirname $0)/..; CUT=$5 NODES=${6:-cut} TH=${TH:-6} HARD=${HARD:-box/wB.hard.npz} ./py box/train2.py $1 $2 $3 $4 > $4.log 2>&1
