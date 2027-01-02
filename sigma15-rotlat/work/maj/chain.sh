#!/bin/sh
# chain.sh rounds sweeps big NAME:K:z0:z1 ... : polish.py for the stretches one after another
cd "$(dirname "$(readlink -f "$0")")"; D=$HOME/.cache/rotlatM/final; mkdir -p $D; r=$1; s=$2; b=$3; shift 3
for x in "$@"; do IFS=: read n K a z <<X
$x
X
echo "== $n $K $a $z"; ./pw polish.py $K $a $z $D/$n.npz $r $s $b && echo "FINISHED $n"; done; echo ALLDONE
