#!/usr/bin/env bash
# loop.sh START.pt NAME K0 N SECS : N rounds of: pool of one-far triangles, training, Lean's near check (margin .1), far check, failing leaves into the pool. Certificates /tmp/rl15/NAMEk.pt, copies in rotlat/data
cd ~/claude/disk42-search/fifteen; T=/tmp/rl15; c=$1; export TH=6 ACT=40000 LOOK=400000 P0=1 ES=${ES:-.3} EC=${EC:-.6} JL=${JL:-3} SB=1 W=${W:-.0005} FW=${FW:-.12} LR=${LR:-.0002}
export WIN=${WIN:-'[(.25,.57),(1.43,1.56),(1.99,2.03)]'} WIN2=${WIN2:-'[(1.45,1.48),(1.99,2.01)]'}
for ((k=$3;k<$3+$4;k++)); do n=$2$k; echo "=== $n from $c $(date +%H:%M)"
H=$(ls -tr $T/hard_*.npz | tr '\n' ' '); ./py rotlat/one_far3.py $c $T/one_$n.npz $H; O=$(ls -t $T/one_*.npz | head -3 | paste -sd,)
ONE=$O ./py rotlat/ft.py $5 $n $c > $T/$n.log 2>&1 || { tail -n3 $T/$n.log; exit 1; }; tail -n1 $T/$n.log; c=$T/$n.pt; cp $c rotlat/data/
./py rotlat/triangles/farcheck.py $c rotlat/data/allow.json --hard $T/hard_$n.npz 2>&1 | tail -n8 | cut -c1-250
TH=10 MARGIN=.1 bash rotlat/cyc.sh $c $T/leaf_$n.hard.npz 2>&1 | cut -c1-120 | head -9; [ "$(cat $T/dia/ok)" = 1 ] && { echo "=== NO FAILURE $n"; [ "${STOP:-1}" = 1 ] && break; }
./py rotlat/addpool.py $T/leaf_$n.hard.npz | tail -n1; ./py rotlat/leafloss.py $c $T/dia/wm.txt add | sed -n "1p;\$p"; done; echo "=== end loop $(date +%H:%M)"
