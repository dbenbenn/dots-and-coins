#!/usr/bin/env bash
# [PROG=2] [CHECK=1] add.sh K:lo:hi bosgame|beelink : PROG=2 for cells near z = 2; CHECK=1 queues only probe and hard roots (files not final yet). a final stretch of wave files (~/.cache/rotlatM/out) goes into pairs and scans and into the queue of the machine (probe and hard roots, then the proof; the scans always on bosgame)
set -e; H=$(dirname $(dirname $(realpath $0))); S=${SER:-$HOME/.cache/rotlatM/out}; export LEAN_PRIORITY=8; cd $H
python3 bes/pbulk.py init $H/pairs --allow data/allow.json --cells data/zcells.json --series $S --only $1 --prog ${PROG:-1} ${REPLACE:+--replace}; [ -n "$CHECK" ] || python3 bes/bulk.py init $H/scans --allow data/allow.json --cells data/zcells.json --series pairs/series --only $1
python3 pairs/pbulk.py nodes pairs -j 1 --only $1 | tail -1; python3 bes/table.py
if [ -n "$CHECK" ]; then echo "check $1" >> pairs/queue-bosgame.txt; exit 0; fi
if [ $2 = beelink ]; then bash bes/bl.sh push; printf 'check %s\npair %s\n' $1 $1 | ssh beelink "cat >> jobs/rotlat-pairs/queue.txt"; else printf 'check %s\npair %s\n' $1 $1 >> pairs/queue-bosgame.txt; fi
echo scan >> pairs/queue-bosgame.txt
