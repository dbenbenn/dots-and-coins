#!/usr/bin/env bash
# batch.sh HOURS LIMITSECONDS THREADS  then lines on stdin:  TAG CLASS N [VAR=VALUE ...]; runs them side by side
export OMP_NUM_THREADS=$3; H=$1; L=$2; T=()
while read -r tag cls n vars; do T+=("$tag"); (env TAG=$tag $vars timeout $L ./py run.py "$cls" $n $H $POOL >out/$tag.log 2>&1)& done; wait
for t in "${T[@]}"; do printf '%-10s ' $t; tail -n 1 out/$t.log; done
