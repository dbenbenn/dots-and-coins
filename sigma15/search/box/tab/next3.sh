#!/usr/bin/env bash
# next3.sh DIR START.pt FINAL.npz NAME [FLOOR -.15] : (first pool.py -> DIR/pool.hard.npz) table as in next.sh, then training of the small distances alone (small.py) and rounds with a high floor in turn
set -u; cd ~/claude/disk42-search/fifteen; D=$1; F=${5:--.15}; mkdir -p $D
if [ ! -f $D/T.pt ]; then [ $(df --output=avail -BG $HOME | tail -1 | tr -dc 0-9) -lt 80 ] && { echo "less than 80 GB free"; exit 1; }
./py box/tab/rows.py box/tab/g16/KEEP-T.pt $D $3 || exit 1; ./py box/tab/sidelean.py box/tab/g12/T.pt.side.npz $D/T.pt.side.npz || exit 1; ./py box/tab/freeze.py $D/T.pt check | tail -1 | grep -q False && { echo "frozen part changed"; exit 1; }; fi
ln -sfn ../g4/NS.npy $D/NS.npy; cp -f $2 $D/s0.pt; chmod u+w $D/s0.pt          # hard triangles: only those of DIR (one file made by pool.py, and what the rounds add)
ls $D/*.hard.npz > /dev/null || exit 1
sm(){ local H=$(ls -t $D/*.hard.npz | head -12 | paste -sd,); echo "=== small $2 from $1 $(date +%H:%M)"; TH=8 OMP_NUM_THREADS=8 SLOSS=.5 NODES=old POOL=60000 THIN=.6 FARX=.4 FLOOR=$F LR=${4:-.002} HARD=$H ./py -u box/tab/small.py $D/T.pt $D/$1.pt ${3:-200} $D/$2 | rg "it |end" | tail -3; }
sm s0 $4s; bash box/tab/floor.sh $D $4s ${4}a $F .00006 2 300; sm ${4}a2 ${4}t 150 .001; bash box/tab/floor.sh $D ${4}t ${4}b $F .00003 3 300; sm ${4}b3 ${4}u 120 .0003; bash box/tab/floor.sh $D ${4}u ${4}c -.2 .00001 1 300; echo "=== final ${4}c1"; CAP=10000000 bash box/tab/bb.sh $D $D/${4}c1 -.05 280 8 | cut -c1-150
