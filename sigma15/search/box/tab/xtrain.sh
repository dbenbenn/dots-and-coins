#!/usr/bin/env bash
# xtrain.sh TAG "EXTRA" START SECS : on beelink (~/jobs/sigma15-t3): training against T with the extra loss EXTRA by class (extra.py; "DE 0": none): what level can a certificate reach? Result g3/TAG.pt, TAG.log
set -e; cd ~/jobs/sigma15-t3; G=box/tab/g3; [ -f $G/T.pt ] || { zstd -d -q -f $G/Tq.pt.zst -o $G/Tq.pt; ./py box/tab/unq.py $G/Tq.pt $G/T.pt; rm $G/Tq.pt; }
T=$G/T_$1.pt; ./py box/tab/extra.py $G/T.pt $T "$2"; H=box/tab/h40.hard.npz; for f in $G/*.hard.npz; do H=$H,$f; done
TH=15 OMP_NUM_THREADS=15 SLOSS=.5 NODES=old POOL=60000 T0=.06 T1=.02 LR=${LR:-.002} HARD=$H ./py -u box/tab/train3.py $T $G/$3.pt $4 $G/$1; rm $T $T.side.npz
