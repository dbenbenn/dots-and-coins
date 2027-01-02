#!/bin/sh
# mergeall.sh: the merges asked by the coordinator (13:5x): export to out-M/NAME, singular scan, dense verification
cd "$(dirname "$(readlink -f "$0")")"; F=$HOME/.cache/rotlatM/final; M=$HOME/.cache/rotlatM/out-M
for s in J:J3h2:1.99998:2.0005 E:E6f:1.99998:2.0005 J:J3h2:1.99995:2.0005 J:J3h2:1.9999:2.0005 J:J3h2:1.9998:2.0005 J:J3h2:1.9995:2.0005 E:E6f:1.99995:2.0005 E:E6f:1.9995:2.0005; do
 IFS=: read K N a b <<X
$s
X
 nm=M$K-$a-$b; mkdir -p $M/$nm; echo "== $nm"
 ./pw merge.py $K $F/$N.npz $a $b $F/$nm.npz && ./pw export.py $K $F/$nm.npz $M/$nm .05 .04 | tee $M/$nm/$nm.table
 ./pw singular.py $K $F/$nm.npz; ./pw verify.py $K $F/$nm.npz $F/$nm-v.npz; echo "FINISHED $nm"; done; echo ALLDONE
