#!/usr/bin/env bash
# round.sh DIR START TAG SECS T0 T1 : trains on beelink against DIR/T.pt (sent in half precision, compressed), from the certificate DIR/START.pt with the hard sets of h40 and of all certificates of DIR; result DIR/TAG.pt, DIR/TAG.hard.npz; then where.py and split.py on bosgame
# SKIP=1: the table is there already
set -e; cd ~/claude/disk42-search/fifteen; D=$1; R=jobs/sigma15-train/box/tab; H=box/tab/h40.hard.npz
if [ -z "$SKIP" ]; then ./py - $D <<'P'
import sys,torch; D=sys.argv[1]; d=torch.load(D+'/T.pt',weights_only=False,mmap=True); torch.save({k:(v.half() if k in('SZ','TT','Z') else v) for k,v in d.items()},D+'/Th.pt')
P
fi
for f in $D/*.hard.npz; do b=$(basename $D)_$(basename $f); rsync -a $f beelink:$R/$b; H=$H,box/tab/$b; done; rsync -a $D/$2.pt beelink:$R/$3_start.pt; rsync -a $D/T.pt.side.npz beelink:$R/Th.pt.side.npz
[ -z "$SKIP" ] && zstd -q -1 -T6 -c $D/Th.pt | ssh beelink "zstd -q -d > $R/Th.pt.tmp && mv $R/Th.pt.tmp $R/Th.pt" && rm $D/Th.pt; true
bash box/tab/btrain.sh $3 "TH=${BTH:-11} OMP_WAIT_POLICY=PASSIVE SLOSS=.5 NODES=${NODES:-old} NM=${NM:-0} POOL=${POOL:-24000} T0=$5 T1=$6 HARD=$H" box/tab/Th.pt box/tab/$3_start.pt $4
bash box/tab/follow.sh $3 $D/$3; ./py box/tab/where.py $D/T.pt $D/$3; ./py box/tab/split.py $D $D/$3 ${AB:-0}
