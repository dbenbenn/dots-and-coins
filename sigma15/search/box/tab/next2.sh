#!/usr/bin/env bash
# next2.sh DIR START.pt FINAL.npz NAME : table as in next.sh, then floor.sh with a high floor
set -u; cd ~/claude/disk42-search/fifteen; D=$1; [ $(df --output=avail -BG $HOME | tail -1 | tr -dc 0-9) -lt 80 ] && { echo "less than 80 GB free"; exit 1; }
./py box/tab/rows.py box/tab/g16/KEEP-T.pt $D $3 || exit 1; ./py box/tab/sidelean.py box/tab/g12/T.pt.side.npz $D/T.pt.side.npz || exit 1; ./py box/tab/freeze.py $D/T.pt check | tail -1 | grep -q False && { echo "frozen part changed"; exit 1; }
./py box/tab/blk.py $D/../g16/KEEP-T.pt $3 | cut -c1-330; ln -sfn ../g4/NS.npy $D/NS.npy; for f in $(dirname $2)/*.hard.npz box/tab/g17/*.hard.npz; do ln -sfn "$(readlink -f $f)" $D/$(basename $f); done; cp -f $2 $D/s0.pt; chmod u+w $D/s0.pt
bash box/tab/floor.sh $D s0 ${4}a -.15 .00006 3 300; bash box/tab/floor.sh $D ${4}a3 ${4}b -.15 .00002 3 300; ./py box/tab/avg.py $D/$4m.pt $D/${4}b1.pt $D/${4}b2.pt $D/${4}b3.pt; bash box/tab/floor.sh $D $4m ${4}c -.2 .00001 1 300; echo "=== final ${4}c1"; CAP=10000000 bash box/tab/bb.sh $D $D/${4}c1 -.05 280 8 | cut -c1-150
