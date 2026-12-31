#!/usr/bin/env bash
# campaign.sh OUTDIR PER_REGION PROCS SECS SEED [env of fitx.py] : random budget samples and their cheapest settings
# Pass RF, LIBR, PN through `env` on the command line: section.py starts jobs without the caller's variables (a run was lost to that on 26 December).
: ${RF:?} ${LIBR:?} ${PN:?}
mkdir -p $1; echo "RF=$RF LIBR=$LIBR PN=$PN $(git -C $(dirname $0) rev-parse --short HEAD)" | tee $1/settings.txt; cd $(dirname $0)/..; TH=8 ./py exact/budgets.py cert/wB2.pt $1/b.npz $5 $2
for k in $(seq 0 $(($3-1))); do TH=${FT:-2} ./py exact/fitx.py $1/b.npz $k/$3 $4 > $1/f_$k.txt 2>$1/f_$k.err & done; wait; cat $1/f_*.txt | wc -l
