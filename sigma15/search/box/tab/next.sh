#!/usr/bin/env bash
# next.sh DIR START.pt FINAL.npz NAME LOOPS : table = g16 + Lean's rows + Lean's S (as auto.sh), then big2.sh from START (sigma15-native, 30 December)
set -u; cd ~/claude/disk42-search/fifteen; D=$1; [ $(df --output=avail -BG $HOME | tail -1 | tr -dc 0-9) -lt 80 ] && { echo "less than 80 GB free"; exit 1; }
./py box/tab/rows.py box/tab/g16/KEEP-T.pt $D $3 || exit 1; ./py box/tab/sidelean.py box/tab/g12/T.pt.side.npz $D/T.pt.side.npz || exit 1; ./py box/tab/freeze.py $D/T.pt check | tail -1 | grep -q False && { echo "frozen part changed"; exit 1; }
./py box/tab/blk.py $D/../g16/KEEP-T.pt $3 | cut -c1-330; ln -sfn ../g4/NS.npy $D/NS.npy; for f in $(dirname $2)/*.hard.npz box/tab/g17/*.hard.npz; do ln -sfn "$(readlink -f $f)" $D/$(basename $f); done; cp -f $2 $D/s0.pt; chmod u+w $D/s0.pt
exec bash box/tab/big2.sh $D s0 $4 $5
