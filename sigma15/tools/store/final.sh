#!/usr/bin/env bash
# final.sh CERT.pt SIDE.npz DIR [THREADS] : the last step. Rows of all pair files (/tmp/sigma15-native/fin) + certificate + proved runs of S -> `SigmaFifteen.fifteen : 15 <= sigma` in DIR. Every stage is kept: the same command resumes.
# TEST=1: DIR has a store already; the pairs are not touched (PairAll must be there or is missing).
set -e; C=$(realpath $1); SI=$(realpath $2); mkdir -p $3; D=$(realpath $3); T=${4:-8}; H=$(cd "$(dirname "$0")"; pwd); F=${FIN:-/tmp/sigma15-native/fin}; P=$H/../../../.pyenv/bin/python3; export SRUN=${SRUN:-$HOME/claude/disk42-search/fifteen-run/srun} SIDE=$SI
say(){ echo "=== $* $(date +%H:%M)"; }
[ -e $D/libsto.so ] || cp $F/libsto.so $D/libsto.so
if [ -z "${TEST:-}" ]; then
  [ -f $D/rows.ok ] || { say rows; $P $H/onepass.py rows $F $D; rm -f $D/lib/Store*.olean; touch $D/rows.ok; }
  [ -f $D/lib/Store.olean ] || { say store; bash $H/mkdata.sh $D $T; }
fi
say "triangle check without proof"; printf '%s %s' "$C" "$(python3 -c "import os,sys;print(os.stat(sys.argv[1]).st_mtime_ns)" $C)" > $D/stamp
[ -f $D/diag.ok ] || { $P $H/diag.py $C $C $D ${K0:-10}; rg -q '^FAIL' $D/diag.txt && { echo "failing triples: stop"; exit 1; }; touch $D/diag.ok; }
$P $H/mktri.py $D ${NTRI:-8} ${K0:-10}; [ -f $D/src/Fifteen.lean ]
say triangles; $P $H/batch.py $D 1 $T Fine Tri:0-$((${NTRI:-8}-1)) Final
if [ -z "${TEST:-}" ]; then
  [ -f $D/so/xs.so ] || bash $H/libxs.sh $D
  say pairs; M=$($P $H/onepass.py all $F $D | sed 's/ ->.*//'); echo "$M"; for m in $M; do $P $H/batch.py $D 1 $T $m; done
fi
say Fifteen; $P $H/batch.py $D 1 $T Fifteen; cat $D/log/Fifteen.txt | cut -c1-400 | head -20; rg -c 'native_decide' $D/log/Fifteen.txt; rg -n 'sorry' $D/log/*.txt && exit 1; say END
