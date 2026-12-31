#!/usr/bin/env bash
# auto.sh DIR START.pt FINAL.npz [TARGET -.2] [LOOPS 4] : everything that a new batch of Lean's rows needs, one command (bosgame, 8 threads, 25 GB memory, 7 GB disk; as a monitor job):
# table = g16 + rows + Lean's S; branch and bound of START; if it does not close: rounds of training with small steps, mean of the rounds, one more round; at the end the complete check (full.sh). Result DIR/BEST.pt; last line "=== COMPLETE" or "=== NOT CLOSED"
set -u; cd ~/claude/disk42-search/fifteen; D=$1; T=${4:--.2}; N=${5:-4}; n=$(basename $D); say(){ echo "=== $* $(date +%H:%M)"; }
[ $(df --output=avail -BG $HOME | tail -1 | tr -dc 0-9) -lt 80 ] && { say "less than 80 GB free: stopped"; exit 1; }
./py box/tab/rows.py box/tab/g16/KEEP-T.pt $D $3 || exit 1; ./py box/tab/sidelean.py box/tab/g12/T.pt.side.npz $D/T.pt.side.npz || exit 1; ./py box/tab/freeze.py $D/T.pt check | tail -1 | grep -q False && { say "frozen part changed"; exit 1; }
./py box/tab/blk.py $D/../g16/KEEP-T.pt $3 | cut -c1-330; ln -sfn ../g4/NS.npy $D/NS.npy; for f in box/tab/g17/*.hard.npz; do ln -sfn "$(readlink -f $f)" $D/$(basename $f); done; cp -f $2 $D/${n}_a0.pt; chmod u+w $D/${n}_a0.pt; c=${n}_a0
closed(){ o=$(CAP=10000000 bash box/tab/bb.sh $D $D/$1 $2 280 8 2>&1 | cut -c1-150); rg "^target|^thin|unresolved: |\] bound" <<<"$o"; [ "$(rg -c 'done .*\(100.00?%\).* unresolved 0,' <<<"$o")" = 2 ]; }
export DRAW=400000 FARX=.4 THIN=.6 T0=.02 T1=.018 MINE=12000000 CAP=10000000 BS=150 FLOOR=-.55 POOL=250000 MAXS=20
for ((l=1;l<=N;l++)); do if closed $c $T; then cp -f $D/$c.pt $D/BEST.pt; say "closed $c, now completely"; bash box/tab/full.sh $D $D/BEST.pt $T; exit; fi
  hit=; go(){ P=$1 LR=$2 PULL=$3 bash box/tab/rounds.sh $D $4 1 $5 $6 $T | tee $D/last.txt; hit=$(rg -o "=== CLOSED \S+" $D/last.txt | head -1 | sed "s#.*/##"); }          # hit: a round that closed (rounds.sh stops there)
  go ${n}_${l}r .00003 .015 $c 2 240; [ -n "$hit" ] && { c=$hit; continue; }; go ${n}_${l}s .000015 .01 ${n}_${l}r2 2 240; [ -n "$hit" ] && { c=$hit; continue; }
  a=; for x in r2 s1 s2; do [ -f $D/${n}_$l$x.pt ] && a="$a $D/${n}_$l$x.pt"; done; [ -z "$a" ] && { say "NOT CLOSED: training failed"; exit 1; }; ./py box/tab/avg.py $D/${n}_m$l.pt $a; go ${n}_${l}t .00001 .01 ${n}_m$l 1 200; c=${n}_${l}t1; done
closed $c $T && { cp -f $D/$c.pt $D/BEST.pt; bash box/tab/full.sh $D $D/BEST.pt $T; exit; }; say "NOT CLOSED after $N loops, last certificate $c"
