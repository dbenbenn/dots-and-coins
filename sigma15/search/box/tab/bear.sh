#!/usr/bin/env bash
# bear.sh TAG "EXTRA" START SECS : on bosgame: level a certificate reaches against T + extra loss by class (extra.py). Result g3/x/TAG.pt; the raised table is deleted again
set -e; cd ~/claude/disk42-search/fifteen; G=box/tab/g3; mkdir -p $G/x; T=$G/x/T_$1.pt; ./py box/tab/extra.py $G/T.pt $T "$2"; H=box/tab/h40.hard.npz; for f in $G/*.hard.npz; do H=$H,$f; done
TH=8 OMP_NUM_THREADS=8 SLOSS=.5 NODES=old POOL=60000 T0=${T0:-.08} T1=${T1:-.025} LR=${LR:-.002} HARD=$H nice -n 10 ./py -u box/tab/train3.py $T $G/$3.pt $4 $G/x/$1; ./py box/tab/where.py $T $G/x/$1 | cut -c1-110 | head -16; rm $T $T.side.npz; echo "=== end $1"
