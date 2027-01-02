#!/usr/bin/env bash
# dia.sh CERT.pt [DIR]: Lean's complete triangle check (no proof) of a near certificate on the FINAL store of fifteen-run/final (copied, never changed). ~5 min, 8 threads
set -e; cd ~/claude/disk42-search/fifteen; C=$(realpath $1); D=${2:-/tmp/rl15/dia}; F=~/claude/disk42-search/fifteen-run/final; H=lean/native/store
mkdir -p $D/lib $D/src $D/log
if [ ! -s $D/lib/Store.olean ]; then for f in $F/lib/Store*.olean; do case $f in *StoreCert*|*StoreEq*|*StoreRuns*) ;; *) cp --reflink=auto $f $D/lib/;; esac; done; cp --reflink=auto $F/{ix.bin,meta.json} $F/*.bin $D/; fi
export SRUN=~/claude/disk42-search/fifteen-run/srun SIDE=$PWD/box/tab/g41/T.pt.side.npz TH=${TH:-8}
printf '%s %s' "$C" "$(python3 -c "import os,sys;print(os.stat(sys.argv[1]).st_mtime_ns)" $C)" > $D/stamp
.pyenv/bin/python3 $H/diag.py $C $C $D 10
