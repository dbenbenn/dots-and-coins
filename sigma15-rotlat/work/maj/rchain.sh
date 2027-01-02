#!/bin/sh
# rchain.sh rounds NAME:K:z0:z1[:fix] ...: repair.py (dense verification every round) of final/NAME.npz into final/NAME-r.npz, one after another
cd "$(dirname "$(readlink -f "$0")")"; D=$HOME/.cache/rotlatM/final; r=$1; shift
for x in "$@"; do IFS=: read n K a z fx <<X
$x
X
echo "== $n $K $a $z"; env T=${T:-2} ./pw repair.py $K $D/$n.npz $a $z $D/$n-r.npz $r 6 15000 250 ${fx:-0} && echo "FINISHED $n"; done; echo ALLDONE
