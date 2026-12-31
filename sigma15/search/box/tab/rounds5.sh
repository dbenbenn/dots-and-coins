#!/usr/bin/env bash
# rounds.sh DIR START K N SECS TARGET : N rounds on an unchanged table: training from START (lround.sh), mining of narrow maxima (mine.py, MINE triangles, 0 = off), branch and bound at TARGET as soon as the miner finds at most 3 spots above -.3; what they find trains the next round. Certificates DIR/${P}K.pt, ... Stops when the branch and bound closes.
cd ~/claude/disk42-search/fifteen; export LR=${LR:-.0015} POOL=${POOL:-60000} SLOSS=.5 NODES=old; D=$1; c=$2; k=$3; P=${P:-u}
for ((i=0;i<$4;i++)); do t=$P$k; echo "=== $D/$t from $c at $6 $(date +%H:%M)"; bash box/tab/lround5.sh $D $c $t $5 ${T0:-.04} ${T1:-.02} 2>&1 | rg "^ *[0-9]+s it|end:|^largest|^ +[0-9.]+ +[-.0-9]"
s=0; if [ "${MINE:-6000000}" != 0 ]; then o=$(./py box/tab/mine.py $D/T.pt $D/$t.pt $D/bb_${t}m.hard.npz ${MINE:-6000000} $k$RANDOM); echo "mine: $o" | head -4; s=$(rg -o '[0-9]+ above -.3,' <<<"$o" | cut -d' ' -f1); fi
if [ "${s:-0}" -le ${MAXS:-3} ]; then o=$(bash box/tab/bb.sh $D $D/$t $6 ${BS:-200} 8 | cut -c1-150); echo "$o"; if [ "$(rg -c 'done .*\(100.00?%\).* unresolved 0,' <<<"$o")" = 2 ] && ! rg -q capped <<<"$o"; then echo "=== CLOSED $D/$t at $6 $(date +%H:%M)"; break; fi; fi
c=$t; k=$((k+1)); done; echo "=== end"
