#!/usr/bin/env bash
# pairs1.sh DIR [THREADS] : the part of final.sh that does not need the certificate: rows, store, all pairs (PairAll). final.sh goes on in the same DIR
set -e; mkdir -p $1; D=$(realpath $1); T=${2:-8}; H=$(cd "$(dirname "$0")"; pwd); F=${FIN:-/tmp/sigma15-native/fin}; P=$H/../../../.pyenv/bin/python3; export SRUN=${SRUN:-$HOME/claude/disk42-search/fifteen-run/srun}
say(){ echo "=== $* $(date +%H:%M)"; }
[ -e $D/libsto.so ] || cp $F/libsto.so $D/libsto.so
[ -f $D/rows.ok ] || { say rows; $P $H/onepass.py rows $F $D; rm -f $D/lib/Store*.olean; touch $D/rows.ok; }
[ -f $D/lib/Store.olean ] || { say store; bash $H/mkdata.sh $D $T; }
[ -f $D/so/xs.so ] || bash $H/libxs.sh $D
say pairs; M=$($P $H/onepass.py all $F $D | sed 's/ ->.*//'); echo "$M"; for m in $M; do $P $H/batch.py $D 1 $T $m; done; say PAIREND
